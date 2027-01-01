"""Unified persistence layer for MathWars: SQLite (local/tests) and Cloud Firestore (Cloud Run prod).

Both backends expose the exact same contract for:
- Sequents across 4 Theories (curated + user/Gemini-authored via Sequent Studio)
- Content-addressed Proof-DAG Join-Semilattice CRDT (`proof_nodes`: idempotent set-union by
  `state_id`, set-union `children_ids`, monotone additive `(visits, value_sum)`)
- Canonical verified Solutions (grouped by alpha-normalized AST `canonical_hash`)
- Dual-axis (`clear` & `clever`) RACE rating sketches + global solver-density RACE sketch
- Solver profiles (solved sequent set, rolling style embeddings, per-solution votes)
"""

from __future__ import annotations

import json
import sqlite3
import threading
import time
import uuid
from pathlib import Path
from typing import Any

import numpy as np

from .fitch import canonicalize_proof, lean_to_fitch
from .mcts import compute_state_id
from .ranking import (
    RaceSketch,
    RankedCandidate,
    SimHashLSH,
    SolutionRatingSketches,
    mmr_rerank,
    rm3_viewer_profile,
)
from .sequents import CURATED_SEQUENTS
from .sheet import lean_to_sheet, merge_sheet_lattice, sheet_to_lean


class MathWarsStore:
    """Thread-safe persistence + Proof-DAG CRDT + RACE/RM3/MMR ranking service."""

    def __init__(
        self,
        *,
        backend: str = "sqlite",
        sqlite_path: Path | None = None,
        collection_prefix: str = "mathwars_",
        embedding_dim: int = 768,
    ) -> None:
        self.backend = backend
        self.embedding_dim = int(embedding_dim)
        self.lsh = SimHashLSH(dim=self.embedding_dim, rows=16, bits=6, seed=20261231)
        self._lock = threading.RLock()
        self._dag_seq: dict[str, int] = {}
        self._collection_prefix = collection_prefix

        self._conn: sqlite3.Connection | None = None
        self._fs: Any = None
        self._firestore_mod: Any = None

        if backend == "firestore":
            from google.cloud import firestore

            self._firestore_mod = firestore
            self._fs = firestore.Client()
        else:
            db_path = str(sqlite_path or ":memory:")
            if db_path != ":memory:":
                Path(db_path).parent.mkdir(parents=True, exist_ok=True)
            self._conn = sqlite3.connect(db_path, check_same_thread=False)
            self._conn.row_factory = sqlite3.Row
            self._conn.execute("PRAGMA journal_mode=WAL")
            self._init_sqlite_schema()

        self._density_sketch = self._load_density_sketch()
        self._bootstrap_seed_sequents()

    def _init_sqlite_schema(self) -> None:
        assert self._conn is not None
        self._conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS sequents (
                id TEXT PRIMARY KEY,
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS proof_nodes (
                state_id TEXT PRIMARY KEY,
                sequent_id TEXT NOT NULL,
                parent_id TEXT,
                visits INTEGER NOT NULL DEFAULT 0,
                value_sum REAL NOT NULL DEFAULT 0.0,
                children_json TEXT NOT NULL DEFAULT '[]',
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_proof_nodes_sequent ON proof_nodes(sequent_id, created_at);
            CREATE TABLE IF NOT EXISTS solutions (
                id TEXT PRIMARY KEY,
                sequent_id TEXT NOT NULL,
                canonical_hash TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL,
                UNIQUE(sequent_id, canonical_hash)
            );
            CREATE INDEX IF NOT EXISTS idx_solutions_sequent ON solutions(sequent_id);
            CREATE TABLE IF NOT EXISTS solvers (
                solver_id TEXT PRIMARY KEY,
                payload_json TEXT NOT NULL,
                updated_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS global_sketches (
                key TEXT PRIMARY KEY,
                payload_json TEXT NOT NULL,
                updated_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS solver_memories (
                id TEXT PRIMARY KEY,
                solver_id TEXT NOT NULL,
                sequent_id TEXT NOT NULL DEFAULT '',
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_solver_memories_solver ON solver_memories(solver_id, created_at);
            """
        )
        self._conn.commit()

    def _fs_col(self, name: str) -> Any:
        return self._fs.collection(f"{self._collection_prefix}{name}")

    def _load_density_sketch(self) -> RaceSketch:
        if self.backend == "firestore":
            doc = self._fs_col("global_sketches").document("solver_density").get()
            if doc.exists:
                return RaceSketch.from_dict(doc.to_dict(), lsh=self.lsh)
            return RaceSketch(self.lsh)
        with self._lock:
            assert self._conn is not None
            row = self._conn.execute("SELECT payload_json FROM global_sketches WHERE key = 'solver_density'").fetchone()
            if row:
                return RaceSketch.from_dict(json.loads(row["payload_json"]), lsh=self.lsh)
            return RaceSketch(self.lsh)

    def _save_density_sketch(self) -> None:
        data = self._density_sketch.to_dict()
        now = time.time()
        if self.backend == "firestore":
            self._fs_col("global_sketches").document("solver_density").set(data)
            return
        with self._lock:
            assert self._conn is not None
            self._conn.execute(
                "INSERT INTO global_sketches(key, payload_json, updated_at) VALUES ('solver_density', ?, ?) "
                "ON CONFLICT(key) DO UPDATE SET payload_json = excluded.payload_json, updated_at = excluded.updated_at",
                (json.dumps(data), now),
            )
            self._conn.commit()

    # --- Sequents (Uniform Arena Entities in Firestore / SQLite with Aggregated Stats) ---

    def _bootstrap_seed_sequents(self) -> None:
        """Upsert initial seed Sequents into `sequents` while preserving live aggregated counts."""
        existing_by_id = {s["id"]: s for s in self.list_sequents()}
        for spec in CURATED_SEQUENTS:
            cur = existing_by_id.get(spec.id)
            if cur is None or cur.get("seed_hash") != spec.seed_hash:
                fresh = spec.to_detail(solved=False)
                if cur is not None:
                    fresh["solve_count"] = int(cur.get("solve_count", 0))
                    fresh["solution_count"] = int(cur.get("solution_count", 0))
                    if "created_at" in cur:
                        fresh["created_at"] = cur["created_at"]
                self.save_sequent(fresh)

    def _refresh_sequent_aggregates(self, sequent_id: str, raw_sols: list[dict[str, Any]] | None = None) -> None:
        """Recompute and persist `(solve_count, solution_count)` on `sequents/{sequent_id}`."""
        sols = raw_sols if raw_sols is not None else self._list_raw_solutions(sequent_id)
        solution_count = len(sols)
        unique_solvers = {str(sid) for s in sols for sid in (s.get("solver_ids") or ()) if sid}
        solve_count = len(unique_solvers) if unique_solvers else sum(int(s.get("solver_count", 1)) for s in sols)
        if self.backend == "firestore":
            ref = self._fs_col("sequents").document(sequent_id)
            if ref.get().exists:
                ref.update({"solve_count": solve_count, "solution_count": solution_count})
            return
        with self._lock:
            assert self._conn is not None
            row = self._conn.execute("SELECT payload_json FROM sequents WHERE id = ?", (sequent_id,)).fetchone()
            if row:
                doc = json.loads(row["payload_json"])
                doc["solve_count"] = solve_count
                doc["solution_count"] = solution_count
                self._conn.execute(
                    "UPDATE sequents SET payload_json = ? WHERE id = ?",
                    (json.dumps(doc), sequent_id),
                )
                self._conn.commit()

    def list_sequents(self, *, solver_id: str | None = None) -> list[dict[str, Any]]:
        solved_set = set(self.get_solver(solver_id)["solved_sequents"]) if solver_id else set()
        if self.backend == "firestore":
            docs = [d.to_dict() for d in self._fs_col("sequents").stream()]
        else:
            with self._lock:
                assert self._conn is not None
                rows = self._conn.execute("SELECT payload_json FROM sequents ORDER BY created_at ASC").fetchall()
                docs = [json.loads(r["payload_json"]) for r in rows]
        for d in docs:
            d.setdefault("solve_count", 0)
            d.setdefault("solution_count", 0)
            if not d.get("signature_latex") and d.get("theorem_signature"):
                from .mathjson import signature_to_latex

                d["signature_latex"] = signature_to_latex(str(d["theorem_signature"]))
            d["solved"] = d["id"] in solved_set
        docs.sort(key=lambda s: (int(s.get("tier", 1)), s.get("theory", ""), s.get("id", "")))
        return docs

    def get_sequent(self, sequent_id: str, *, solver_id: str | None = None) -> dict[str, Any] | None:
        solved_set = set(self.get_solver(solver_id)["solved_sequents"]) if solver_id else set()
        if self.backend == "firestore":
            doc = self._fs_col("sequents").document(sequent_id).get()
            data = doc.to_dict() if doc.exists else None
        else:
            with self._lock:
                assert self._conn is not None
                row = self._conn.execute("SELECT payload_json FROM sequents WHERE id = ?", (sequent_id,)).fetchone()
                data = json.loads(row["payload_json"]) if row else None
        if data is None:
            return None
        data.setdefault("solve_count", 0)
        data.setdefault("solution_count", 0)
        if not data.get("signature_latex") and data.get("theorem_signature"):
            from .mathjson import signature_to_latex

            data["signature_latex"] = signature_to_latex(str(data["theorem_signature"]))
        if isinstance(data.get("starter_sheet"), dict) and "lattice_summary" not in data["starter_sheet"]:
            from .sheet import Sheet

            data = {**data, "starter_sheet": Sheet.from_dict(data["starter_sheet"]).to_dict()}
        if solver_id:
            data["solved"] = sequent_id in solved_set
        root_node = self.ensure_root_proof_node(data)
        data["root_state_id"] = root_node["state_id"]
        return data

    def save_sequent(self, seq_dict: dict[str, Any]) -> dict[str, Any]:
        """Persist a Sequent document uniformly in Firestore / SQLite."""
        seq_dict.setdefault("solve_count", 0)
        seq_dict.setdefault("solution_count", 0)
        with self._lock:
            now = time.time()
            if self.backend == "firestore":
                self._fs_col("sequents").document(seq_dict["id"]).set(seq_dict)
            else:
                assert self._conn is not None
                self._conn.execute(
                    "INSERT INTO sequents(id, payload_json, created_at) VALUES (?, ?, ?) "
                    "ON CONFLICT(id) DO UPDATE SET payload_json = excluded.payload_json",
                    (seq_dict["id"], json.dumps(seq_dict), now),
                )
                self._conn.commit()
            self.ensure_root_proof_node(seq_dict)
            return seq_dict

    # --- Content-Addressed Proof-DAG Join-Semilattice CRDT ---

    def ensure_root_proof_node(self, sequent: dict[str, Any]) -> dict[str, Any]:
        starter_lean = str(sequent.get("starter_lean") or "")
        root_op = ["@init", starter_lean.strip()]
        root_id = compute_state_id(sequent["id"], None, root_op)
        expected_sheet_dict = sequent.get("starter_sheet")
        if not isinstance(expected_sheet_dict, dict) or not expected_sheet_dict.get("cells"):
            expected_sheet_dict = lean_to_sheet(
                starter_lean,
                theorem_name=sequent["theorem_name"],
                theorem_signature=sequent["theorem_signature"],
            ).to_dict()
        existing = self.get_proof_node(root_id)
        if existing is not None:
            ex_cells = (existing.get("sheet") or {}).get("cells") or []
            exp_cells = expected_sheet_dict.get("cells") or []
            if [(c.get("id"), c.get("formula")) for c in ex_cells] == [
                (c.get("id"), c.get("formula")) for c in exp_cells
            ]:
                return existing
            # Root starter sheet structure changed (e.g. parser/seed update): refresh root sheet while keeping DAG children & MCTS stats
            from .sheet import Sheet

            refreshed_sheet = Sheet.from_dict(expected_sheet_dict)
            compiled = sheet_to_lean(refreshed_sheet)
            if self.backend == "firestore":
                self._fs_col("proof_nodes").document(root_id).update(
                    {"sheet": refreshed_sheet.to_dict(), "lean_body": compiled.tactic_body}
                )
                return self.get_proof_node(root_id) or existing
            with self._lock:
                assert self._conn is not None
                updated_payload = {
                    k: v
                    for k, v in {
                        **existing,
                        "sheet": refreshed_sheet.to_dict(),
                        "lean_body": compiled.tactic_body,
                    }.items()
                    if k not in ("visits", "value_sum", "children_ids", "created_at")
                }
                self._conn.execute(
                    "UPDATE proof_nodes SET payload_json = ? WHERE state_id = ?",
                    (json.dumps(updated_payload), root_id),
                )
                self._conn.commit()
            return self.get_proof_node(root_id) or existing
        from .sheet import Sheet

        sheet = Sheet.from_dict(expected_sheet_dict)
        compiled = sheet_to_lean(sheet)
        node = {
            "state_id": root_id,
            "sequent_id": sequent["id"],
            "parent_id": None,
            "op": root_op,
            "prior": 1.0,
            "sheet": sheet.to_dict(),
            "lean_body": compiled.tactic_body,
            "verification": None,
        }
        return self.upsert_proof_node(node)

    def _normalize_loaded_node(self, payload: dict[str, Any]) -> dict[str, Any]:
        sheet_raw = payload.get("sheet")
        if isinstance(sheet_raw, dict) and "lattice_summary" not in sheet_raw:
            from .sheet import Sheet

            payload = {**payload, "sheet": Sheet.from_dict(sheet_raw).to_dict()}
        return payload

    def get_proof_node(self, state_id: str) -> dict[str, Any] | None:
        if self.backend == "firestore":
            doc = self._fs_col("proof_nodes").document(state_id).get()
            return self._normalize_loaded_node(doc.to_dict()) if doc.exists else None
        with self._lock:
            assert self._conn is not None
            row = self._conn.execute(
                "SELECT visits, value_sum, children_json, payload_json, created_at FROM proof_nodes WHERE state_id = ?",
                (state_id,),
            ).fetchone()
            if not row:
                return None
            payload = json.loads(row["payload_json"])
            payload["visits"] = int(row["visits"])
            payload["value_sum"] = round(float(row["value_sum"]), 4)
            payload["children_ids"] = json.loads(row["children_json"])
            payload["created_at"] = float(row["created_at"])
            return self._normalize_loaded_node(payload)

    def list_proof_nodes(self, sequent_id: str) -> list[dict[str, Any]]:
        if self.backend == "firestore":
            docs = [
                self._normalize_loaded_node(d.to_dict())
                for d in self._fs_col("proof_nodes").where("sequent_id", "==", sequent_id).stream()
            ]
            docs.sort(key=lambda x: float(x.get("created_at", 0.0)))
            return docs
        with self._lock:
            assert self._conn is not None
            rows = self._conn.execute(
                "SELECT visits, value_sum, children_json, payload_json, created_at FROM proof_nodes "
                "WHERE sequent_id = ? ORDER BY created_at ASC",
                (sequent_id,),
            ).fetchall()
            out: list[dict[str, Any]] = []
            for r in rows:
                p = json.loads(r["payload_json"])
                p["visits"] = int(r["visits"])
                p["value_sum"] = round(float(r["value_sum"]), 4)
                p["children_ids"] = json.loads(r["children_json"])
                p["created_at"] = float(r["created_at"])
                out.append(self._normalize_loaded_node(p))
            return out

    def upsert_proof_node(self, node: dict[str, Any]) -> dict[str, Any]:
        """Idempotent semilattice node union + parent `children_ids` set union."""
        with self._lock:
            state_id = str(node["state_id"])
            parent_id = node.get("parent_id")
            now = time.time()

            if self.backend == "firestore":
                fs = self._firestore_mod
                doc_ref = self._fs_col("proof_nodes").document(state_id)
                snap = doc_ref.get()
                if not snap.exists:
                    full = {
                        **node,
                        "visits": int(node.get("visits", 0)),
                        "value_sum": float(node.get("value_sum", 0.0)),
                        "children_ids": list(node.get("children_ids") or []),
                        "created_at": now,
                    }
                    doc_ref.set(full)
                elif node.get("verification") is not None or node.get("sheet") is not None:
                    prev_doc = snap.to_dict() or {}
                    merged_sheet = (
                        merge_sheet_lattice(prev_doc.get("sheet"), node["sheet"])
                        if isinstance(node.get("sheet"), dict)
                        else prev_doc.get("sheet")
                    )
                    upd: dict[str, Any] = {"sheet": merged_sheet}
                    if node.get("verification") is not None:
                        upd["verification"] = node["verification"]
                    doc_ref.update(upd)
                if parent_id:
                    self._fs_col("proof_nodes").document(str(parent_id)).update(
                        {"children_ids": fs.ArrayUnion([state_id])}
                    )
                seq_key = str(node["sequent_id"])
                self._dag_seq[seq_key] = self._dag_seq.get(seq_key, 0) + 1
                return self.get_proof_node(state_id) or node

            assert self._conn is not None
            existing = self.get_proof_node(state_id)
            if existing is None:
                base_payload = {
                    k: v for k, v in node.items() if k not in ("visits", "value_sum", "children_ids", "created_at")
                }
                self._conn.execute(
                    "INSERT INTO proof_nodes(state_id, sequent_id, parent_id, visits, value_sum, children_json, payload_json, created_at) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                    (
                        state_id,
                        node["sequent_id"],
                        parent_id,
                        int(node.get("visits", 0)),
                        float(node.get("value_sum", 0.0)),
                        json.dumps(list(node.get("children_ids") or [])),
                        json.dumps(base_payload),
                        now,
                    ),
                )
            elif node.get("verification") is not None or node.get("sheet") is not None:
                base_payload = {
                    k: v for k, v in existing.items() if k not in ("visits", "value_sum", "children_ids", "created_at")
                }
                if node.get("verification") is not None:
                    base_payload["verification"] = node["verification"]
                if isinstance(node.get("sheet"), dict):
                    base_payload["sheet"] = merge_sheet_lattice(existing.get("sheet"), node["sheet"])
                self._conn.execute(
                    "UPDATE proof_nodes SET payload_json = ? WHERE state_id = ?",
                    (json.dumps(base_payload), state_id),
                )

            if parent_id:
                prow = self._conn.execute(
                    "SELECT children_json FROM proof_nodes WHERE state_id = ?",
                    (str(parent_id),),
                ).fetchone()
                if prow:
                    cids = list(json.loads(prow["children_json"]))
                    if state_id not in cids:
                        cids.append(state_id)
                        self._conn.execute(
                            "UPDATE proof_nodes SET children_json = ? WHERE state_id = ?",
                            (json.dumps(cids), str(parent_id)),
                        )
            self._conn.commit()
            seq_key = str(node["sequent_id"])
            self._dag_seq[seq_key] = self._dag_seq.get(seq_key, 0) + 1
            res = self.get_proof_node(state_id)
            assert res is not None
            return res

    def get_dag_revision(self, sequent_id: str) -> int:
        return self._dag_seq.get(sequent_id, 0)

    def backprop_proof_node(self, state_id: str, *, value: float) -> None:
        """Commutative additive semilattice update `(visits += 1, value_sum += value)` up `parent_id`."""
        with self._lock:
            cur_id: str | None = state_id
            seen: set[str] = set()
            while cur_id and cur_id not in seen:
                seen.add(cur_id)
                node = self.get_proof_node(cur_id)
                if node is None:
                    break
                if self.backend == "firestore":
                    fs = self._firestore_mod
                    self._fs_col("proof_nodes").document(cur_id).update(
                        {
                            "visits": fs.Increment(1),
                            "value_sum": fs.Increment(float(value)),
                        }
                    )
                else:
                    assert self._conn is not None
                    self._conn.execute(
                        "UPDATE proof_nodes SET visits = visits + 1, value_sum = value_sum + ? WHERE state_id = ?",
                        (float(value), cur_id),
                    )
                    self._conn.commit()
                cur_id = node.get("parent_id")

    # --- Solver Profiles ---

    def get_solver(self, solver_id: str) -> dict[str, Any]:
        if self.backend == "firestore":
            doc = self._fs_col("solvers").document(solver_id).get()
            if doc.exists:
                return doc.to_dict()
        else:
            with self._lock:
                assert self._conn is not None
                row = self._conn.execute(
                    "SELECT payload_json FROM solvers WHERE solver_id = ?", (solver_id,)
                ).fetchone()
                if row:
                    return json.loads(row["payload_json"])
        return {
            "solver_id": solver_id,
            "display_name": f"Solver-{solver_id[:6]}",
            "solved_sequents": [],
            "style_vectors": [],
            "votes": {},  # solution_id -> {"clear": 0|1, "clever": 0|1}
        }

    def save_solver(self, profile: dict[str, Any]) -> None:
        with self._lock:
            now = time.time()
            if self.backend == "firestore":
                self._fs_col("solvers").document(profile["solver_id"]).set(profile)
            else:
                assert self._conn is not None
                self._conn.execute(
                    "INSERT INTO solvers(solver_id, payload_json, updated_at) VALUES (?, ?, ?) "
                    "ON CONFLICT(solver_id) DO UPDATE SET payload_json = excluded.payload_json, updated_at = excluded.updated_at",
                    (profile["solver_id"], json.dumps(profile), now),
                )
                self._conn.commit()

    # --- Persistent Solver Memory (Lemmas, Countermodels, Strategy Notes) ---

    def add_solver_memory(
        self,
        *,
        solver_id: str,
        content: str,
        title: str = "",
        sequent_id: str = "",
        formula: str = "",
    ) -> dict[str, Any]:
        from .mathjson import expr_to_mathjson

        with self._lock:
            now = time.time()
            mem_id = f"mem_{uuid.uuid4().hex[:10]}"
            clean_formula = (formula or "").strip()
            doc = {
                "id": mem_id,
                "solver_id": solver_id,
                "sequent_id": sequent_id,
                "title": (title or content[:48]).strip(),
                "content": content.strip(),
                "formula": clean_formula,
                "math_json": expr_to_mathjson(clean_formula) if clean_formula else "Nothing",
                "created_at": now,
            }
            if self.backend == "firestore":
                self._fs_col("solver_memories").document(mem_id).set(doc)
            else:
                assert self._conn is not None
                self._conn.execute(
                    "INSERT INTO solver_memories(id, solver_id, sequent_id, payload_json, created_at) VALUES (?, ?, ?, ?, ?)",
                    (mem_id, solver_id, sequent_id, json.dumps(doc), now),
                )
                self._conn.commit()
            return doc

    def list_solver_memories(self, solver_id: str, *, query: str = "", limit: int = 30) -> list[dict[str, Any]]:
        if self.backend == "firestore":
            docs = [d.to_dict() for d in self._fs_col("solver_memories").where("solver_id", "==", solver_id).stream()]
            docs.sort(key=lambda x: -float(x.get("created_at", 0.0)))
        else:
            with self._lock:
                assert self._conn is not None
                rows = self._conn.execute(
                    "SELECT payload_json FROM solver_memories WHERE solver_id = ? ORDER BY created_at DESC LIMIT ?",
                    (solver_id, max(1, int(limit) * 3)),
                ).fetchall()
                docs = [json.loads(r["payload_json"]) for r in rows]
        q = (query or "").strip().lower()
        if q:
            docs = [
                d
                for d in docs
                if q in str(d.get("title", "")).lower()
                or q in str(d.get("content", "")).lower()
                or q in str(d.get("formula", "")).lower()
                or q in str(d.get("sequent_id", "")).lower()
            ]
        return docs[: max(1, int(limit))]

    def delete_solver_memory(self, solver_id: str, memory_id: str) -> bool:
        with self._lock:
            if self.backend == "firestore":
                ref = self._fs_col("solver_memories").document(memory_id)
                snap = ref.get()
                if not snap.exists or (snap.to_dict() or {}).get("solver_id") != solver_id:
                    return False
                ref.delete()
                return True
            assert self._conn is not None
            cur = self._conn.execute(
                "DELETE FROM solver_memories WHERE id = ? AND solver_id = ?",
                (memory_id, solver_id),
            )
            self._conn.commit()
            return cur.rowcount > 0

    # --- Verified Solutions & Canonical Grouping ---

    def _list_raw_solutions(self, sequent_id: str) -> list[dict[str, Any]]:
        if self.backend == "firestore":
            return [d.to_dict() for d in self._fs_col("solutions").where("sequent_id", "==", sequent_id).stream()]
        with self._lock:
            assert self._conn is not None
            rows = self._conn.execute(
                "SELECT payload_json FROM solutions WHERE sequent_id = ? ORDER BY created_at ASC",
                (sequent_id,),
            ).fetchall()
            return [json.loads(r["payload_json"]) for r in rows]

    def _get_solution_by_id(self, solution_id: str) -> dict[str, Any] | None:
        if self.backend == "firestore":
            doc = self._fs_col("solutions").document(solution_id).get()
            return doc.to_dict() if doc.exists else None
        with self._lock:
            assert self._conn is not None
            row = self._conn.execute("SELECT payload_json FROM solutions WHERE id = ?", (solution_id,)).fetchone()
            return json.loads(row["payload_json"]) if row else None

    def _save_solution_doc(self, doc: dict[str, Any]) -> None:
        now = time.time()
        if self.backend == "firestore":
            self._fs_col("solutions").document(doc["id"]).set(doc)
        else:
            with self._lock:
                assert self._conn is not None
                self._conn.execute(
                    "INSERT INTO solutions(id, sequent_id, canonical_hash, payload_json, created_at) VALUES (?, ?, ?, ?, ?) "
                    "ON CONFLICT(id) DO UPDATE SET payload_json = excluded.payload_json",
                    (doc["id"], doc["sequent_id"], doc["canonical_hash"], json.dumps(doc), now),
                )
                self._conn.commit()

    def record_verified_submission(
        self,
        *,
        sequent_id: str,
        theorem_signature: str,
        solver_id: str,
        author_label: str,
        lean_body: str,
        sheet_dict: dict[str, Any],
        fitch_tree: dict[str, Any],
        metrics: dict[str, Any],
        embedding: np.ndarray,
        embedding_source: str,
        rubric: dict[str, Any],
        commentary: str = "",
        channel: str = "web",
    ) -> dict[str, Any]:
        """Store or canonically group a kernel-verified Solution and update solver + RACE density."""
        with self._lock:
            _, canon_hash = canonicalize_proof(lean_body)
            vec_list = [round(float(x), 6) for x in embedding.ravel()]

            self._density_sketch = self._load_density_sketch()
            self._density_sketch.insert(embedding, weight=1.0)
            self._save_density_sketch()

            profile = self.get_solver(solver_id)
            if author_label and author_label.strip():
                profile["display_name"] = author_label.strip()[:40]
            if sequent_id not in profile["solved_sequents"]:
                profile["solved_sequents"].append(sequent_id)
            vecs = list(profile.get("style_vectors") or [])
            vecs.append(vec_list)
            profile["style_vectors"] = vecs[-12:]
            self.save_solver(profile)

            all_sols = self._list_raw_solutions(sequent_id)
            existing = None
            for sol in all_sols:
                if sol.get("canonical_hash") == canon_hash:
                    existing = sol
                    break

            if existing is not None:
                solvers_list = list(existing.get("solver_ids") or [])
                if solver_id not in solvers_list:
                    solvers_list.append(solver_id)
                existing["solver_ids"] = solvers_list
                existing["solver_count"] = len(solvers_list)
                self._save_solution_doc(existing)
                self._refresh_sequent_aggregates(sequent_id, all_sols)
                return existing

            sol_id = f"sol_{uuid.uuid4().hex[:12]}"
            sketches = SolutionRatingSketches(self.lsh)
            doc = {
                "id": sol_id,
                "sequent_id": sequent_id,
                "canonical_hash": canon_hash,
                "author_label": profile["display_name"],
                "solver_ids": [solver_id],
                "solver_count": 1,
                "lean_body": lean_body,
                "sheet": sheet_dict,
                "fitch_tree": fitch_tree,
                "metrics": metrics,
                "commentary": commentary,
                "channel": channel,
                "embedding": vec_list,
                "embedding_source": embedding_source,
                "rubric": rubric,
                "sketches": sketches.to_dict(),
                "created_at": time.time(),
            }
            self._save_solution_doc(doc)
            self._refresh_sequent_aggregates(sequent_id, [*all_sols, doc])
            return doc

    def vote_solution(
        self,
        *,
        solution_id: str,
        solver_id: str,
        axis: str,
        value: float = 1.0,
    ) -> dict[str, Any]:
        """Record a solver's Clear or Clever vote into the solution's RACE sketch."""
        with self._lock:
            sol = self._get_solution_by_id(solution_id)
            if sol is None:
                raise KeyError(f"Unknown solution {solution_id!r}")
            profile = self.get_solver(solver_id)
            if sol["sequent_id"] not in set(profile.get("solved_sequents") or ()):
                raise PermissionError("Verify this Sequent before voting on Solutions.")

            own_vecs = [np.asarray(v, dtype=np.float64) for v in (profile.get("style_vectors") or ())]
            if not own_vecs:
                voter_vec = np.asarray(sol["embedding"], dtype=np.float64)
            else:
                voter_vec = rm3_viewer_profile(own_vecs, gamma=0.0)

            sketches = SolutionRatingSketches.from_dict(sol["sketches"], lsh=self.lsh)
            applied_weight = sketches.record_vote(
                axis=axis,
                voter_style_vec=voter_vec,
                value=value,
                density_sketch=self._density_sketch,
            )
            sol["sketches"] = sketches.to_dict()
            self._save_solution_doc(sol)

            votes = dict(profile.get("votes") or {})
            sv = dict(votes.get(solution_id) or {})
            sv[axis] = value
            votes[solution_id] = sv
            profile["votes"] = votes
            self.save_solver(profile)

            return {
                "solution_id": solution_id,
                "axis": axis,
                "applied_damping_weight": round(applied_weight, 4),
                "raw_votes": sketches.raw_votes,
            }

    def get_ranked_gallery(
        self,
        *,
        sequent_id: str,
        viewer_id: str,
        axis: str = "balanced",  # "clear" | "clever" | "balanced"
        mmr_lambda: float = 0.72,
        limit: int = 20,
        require_solved: bool = True,
        override_style_vec: np.ndarray | None = None,
    ) -> dict[str, Any]:
        """Return viewer-matched RACE + RM3 + MMR ranked Solutions."""
        profile = self.get_solver(viewer_id)
        is_solved = sequent_id in set(profile.get("solved_sequents") or ())
        if require_solved and not is_solved:
            return {
                "sequent_id": sequent_id,
                "unlocked": False,
                "solutions": [],
                "message": "Verify a complete Lean 4 proof (0 sorry) to unlock Solutions.",
            }

        raw_sols = self._list_raw_solutions(sequent_id)
        if not raw_sols:
            return {"sequent_id": sequent_id, "unlocked": True, "solutions": [], "ranking_mode": "RACE+RM3+MMR"}

        if override_style_vec is not None:
            viewer_vec = override_style_vec
        else:
            own_vecs = [np.asarray(v, dtype=np.float64) for v in (profile.get("style_vectors") or ())]
            nb_vecs: list[tuple[np.ndarray, float]] = []
            votes_map = profile.get("votes") or {}
            for s in raw_sols:
                sv = votes_map.get(s["id"]) or {}
                score_w = float(sv.get("clear", 0.0)) + float(sv.get("clever", 0.0))
                if score_w > 0:
                    nb_vecs.append((np.asarray(s["embedding"], dtype=np.float64), score_w))
            if own_vecs or nb_vecs:
                viewer_vec = rm3_viewer_profile(own_vecs, nb_vecs, gamma=0.35)
            else:
                viewer_vec = rm3_viewer_profile(
                    [np.asarray(s["embedding"], dtype=np.float64) for s in raw_sols], gamma=0.0
                )

        candidates: list[RankedCandidate] = []
        for sol in raw_sols:
            sketches = SolutionRatingSketches.from_dict(sol["sketches"], lsh=self.lsh)
            clr = sketches.rating_for_viewer(axis="clear", viewer_style_vec=viewer_vec)
            clv = sketches.rating_for_viewer(axis="clever", viewer_style_vec=viewer_vec)
            rel = clr if axis == "clear" else (clv if axis == "clever" else 0.5 * (clr + clv))
            emb = np.asarray(sol["embedding"], dtype=np.float64)
            candidates.append(
                RankedCandidate(
                    solution_id=sol["id"],
                    relevance=rel,
                    embedding=emb,
                    metadata={
                        "doc": sol,
                        "clear_rating": round(clr, 4),
                        "clever_rating": round(clv, 4),
                        "raw_votes": sketches.raw_votes,
                    },
                )
            )

        reranked = mmr_rerank(candidates, lam=mmr_lambda, limit=limit)
        viewer_votes = profile.get("votes") or {}
        items = []
        for cand, mmr_score in reranked:
            doc = cand.metadata["doc"]
            items.append(
                {
                    "id": doc["id"],
                    "author_label": doc["author_label"],
                    "solver_count": doc.get("solver_count", 1),
                    "lean_body": doc["lean_body"],
                    "sheet": doc.get("sheet"),
                    "fitch_tree": doc["fitch_tree"],
                    "metrics": doc["metrics"],
                    "commentary": doc.get("commentary", ""),
                    "rubric": doc.get("rubric", {}),
                    "matched_ratings": {
                        "clear": cand.metadata["clear_rating"],
                        "clever": cand.metadata["clever_rating"],
                        "mmr_score": round(mmr_score, 4),
                    },
                    "raw_votes": cand.metadata["raw_votes"],
                    "viewer_votes": viewer_votes.get(doc["id"], {}),
                }
            )

        return {
            "sequent_id": sequent_id,
            "unlocked": True,
            "axis": axis,
            "mmr_lambda": mmr_lambda,
            "ranking_engine": "RACE-LSH-KDE + RM3 + MMR",
            "local_neighborhood_density": round(self._density_sketch.query(viewer_vec), 3),
            "solutions": items,
        }

    def seed_curated_solutions(self, embed_fn: Any) -> int:
        """Populate initial multi-style reference Solutions on a fresh store."""
        seeded = 0
        for spec in CURATED_SEQUENTS:
            existing_sols = self._list_raw_solutions(spec.id)
            if existing_sols:
                self._refresh_sequent_aggregates(spec.id, existing_sols)
                continue
            for idx, seed in enumerate(spec.seeds):
                fitch_obj = lean_to_fitch(seed.lean_body, theorem_signature=spec.theorem_signature)
                sheet_obj = lean_to_sheet(
                    seed.lean_body,
                    theorem_name=spec.theorem_name,
                    theorem_signature=spec.theorem_signature,
                )
                for c in sheet_obj.cells:
                    if c.role in ("claim", "calc", "goal"):
                        c.hole_kind = "filled"
                        c.proved_bit = True
                vec, src = embed_fn(
                    lean_body=seed.lean_body,
                    fitch_summary=seed.commentary,
                    commentary=seed.commentary,
                    channel="mcp" if seed.style_cluster == "agent_golf" else "web",
                )
                solver_id = f"seed_{seed.style_cluster}_{spec.id}_{idx}"
                sol = self.record_verified_submission(
                    sequent_id=spec.id,
                    theorem_signature=spec.theorem_signature,
                    solver_id=solver_id,
                    author_label=seed.author_label,
                    lean_body=seed.lean_body,
                    sheet_dict=sheet_obj.to_dict(),
                    fitch_tree=fitch_obj.to_dict(),
                    metrics={
                        "step_count": len([ln for ln in seed.lean_body.splitlines() if ln.strip()]),
                        "token_count": len(seed.lean_body.split()),
                        "fitch_depth": 2 if seed.style_cluster == "human_fitch" else 1,
                        "sledgehammer_ratio": 0.1 if seed.style_cluster == "human_fitch" else 0.7,
                        "constructive": True,
                        "axioms": ["propext", "Quot.sound"],
                    },
                    embedding=vec,
                    embedding_source=src,
                    rubric={"source": "seed", "strategy_family": seed.style_cluster},
                    commentary=seed.commentary,
                    channel="mcp" if seed.style_cluster == "agent_golf" else "web",
                )
                for _ in range(seed.initial_clear_votes):
                    self.vote_solution(solution_id=sol["id"], solver_id=solver_id, axis="clear", value=1.0)
                for _ in range(seed.initial_clever_votes):
                    self.vote_solution(solution_id=sol["id"], solver_id=solver_id, axis="clever", value=1.0)
                seeded += 1
        return seeded
