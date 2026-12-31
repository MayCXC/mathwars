"""Unified persistence layer for MathWars: SQLite (local/tests) and Cloud Firestore (Cloud Run prod).

Both backends expose the exact same contract for:
- Katas (curated + user/Gemini-authored via Kata Studio)
- Canonical verified solutions (grouped by AST `canonical_hash`)
- Dual-axis RACE rating sketches + global solver-density RACE sketch
- Solver profiles (solved kata set, rolling style embeddings, per-solution votes)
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
from .katas import CURATED_KATAS
from .ranking import (
    RaceSketch,
    RankedCandidate,
    SimHashLSH,
    SolutionRatingSketches,
    mmr_rerank,
    rm3_viewer_profile,
)


class MathWarsStore:
    """Thread-safe persistence + RACE/RM3/MMR ranking service backed by SQLite or Cloud Firestore."""

    def __init__(
        self,
        *,
        backend: str = "sqlite",
        sqlite_path: Path | None = None,
        firestore_project: str = "",
        collection_prefix: str = "mathwars_",
        embedding_dim: int = 768,
    ) -> None:
        self.backend = backend
        self.embedding_dim = int(embedding_dim)
        self.lsh = SimHashLSH(dim=self.embedding_dim, rows=16, bits=6, seed=20261231)
        self._lock = threading.RLock()
        self._collection_prefix = collection_prefix

        self._conn: sqlite3.Connection | None = None
        self._fs: Any = None

        if backend == "firestore":
            from google.cloud import firestore

            self._fs = firestore.Client(project=firestore_project or None)
        else:
            db_path = str(sqlite_path or ":memory:")
            if db_path != ":memory:":
                Path(db_path).parent.mkdir(parents=True, exist_ok=True)
            self._conn = sqlite3.connect(db_path, check_same_thread=False)
            self._conn.row_factory = sqlite3.Row
            self._conn.execute("PRAGMA journal_mode=WAL")
            self._init_sqlite_schema()

        self._density_sketch = self._load_density_sketch()
        self._ensure_curated_katas()

    def _init_sqlite_schema(self) -> None:
        assert self._conn is not None
        self._conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS katas (
                id TEXT PRIMARY KEY,
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS solutions (
                id TEXT PRIMARY KEY,
                kata_id TEXT NOT NULL,
                canonical_hash TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                created_at REAL NOT NULL,
                UNIQUE(kata_id, canonical_hash)
            );
            CREATE INDEX IF NOT EXISTS idx_solutions_kata ON solutions(kata_id);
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
        assert self._conn is not None
        row = self._conn.execute(
            "SELECT payload_json FROM global_sketches WHERE key = 'solver_density'"
        ).fetchone()
        if row:
            return RaceSketch.from_dict(json.loads(row["payload_json"]), lsh=self.lsh)
        return RaceSketch(self.lsh)

    def _save_density_sketch(self) -> None:
        data = self._density_sketch.to_dict()
        now = time.time()
        if self.backend == "firestore":
            self._fs_col("global_sketches").document("solver_density").set(data)
            return
        assert self._conn is not None
        self._conn.execute(
            "INSERT INTO global_sketches(key, payload_json, updated_at) VALUES ('solver_density', ?, ?) "
            "ON CONFLICT(key) DO UPDATE SET payload_json = excluded.payload_json, updated_at = excluded.updated_at",
            (json.dumps(data), now),
        )
        self._conn.commit()

    def _ensure_curated_katas(self) -> None:
        existing = {k["id"] for k in self.list_katas()}
        for spec in CURATED_KATAS:
            if spec.id not in existing:
                self.save_kata(spec.to_detail(solved=False))

    # --- Katas ---

    def list_katas(self, *, solver_id: str | None = None) -> list[dict[str, Any]]:
        solved_set = set(self.get_solver(solver_id)["solved_katas"]) if solver_id else set()
        if self.backend == "firestore":
            docs = [d.to_dict() for d in self._fs_col("katas").stream()]
        else:
            assert self._conn is not None
            rows = self._conn.execute("SELECT payload_json FROM katas ORDER BY created_at ASC").fetchall()
            docs = [json.loads(r["payload_json"]) for r in rows]
        for d in docs:
            d["solved"] = d["id"] in solved_set
        docs.sort(key=lambda k: (-int(k.get("kyu", 8)), k.get("world", ""), k.get("id", "")))
        return docs

    def get_kata(self, kata_id: str, *, solver_id: str | None = None) -> dict[str, Any] | None:
        if self.backend == "firestore":
            doc = self._fs_col("katas").document(kata_id).get()
            data = doc.to_dict() if doc.exists else None
        else:
            assert self._conn is not None
            row = self._conn.execute("SELECT payload_json FROM katas WHERE id = ?", (kata_id,)).fetchone()
            data = json.loads(row["payload_json"]) if row else None
        if data is None:
            return None
        if solver_id:
            data["solved"] = kata_id in set(self.get_solver(solver_id)["solved_katas"])
        return data

    def save_kata(self, kata_dict: dict[str, Any]) -> dict[str, Any]:
        with self._lock:
            now = time.time()
            if self.backend == "firestore":
                self._fs_col("katas").document(kata_dict["id"]).set(kata_dict)
            else:
                assert self._conn is not None
                self._conn.execute(
                    "INSERT INTO katas(id, payload_json, created_at) VALUES (?, ?, ?) "
                    "ON CONFLICT(id) DO UPDATE SET payload_json = excluded.payload_json",
                    (kata_dict["id"], json.dumps(kata_dict), now),
                )
                self._conn.commit()
            return kata_dict

    # --- Solver Profiles ---

    def get_solver(self, solver_id: str) -> dict[str, Any]:
        if self.backend == "firestore":
            doc = self._fs_col("solvers").document(solver_id).get()
            if doc.exists:
                return doc.to_dict()
        else:
            assert self._conn is not None
            row = self._conn.execute("SELECT payload_json FROM solvers WHERE solver_id = ?", (solver_id,)).fetchone()
            if row:
                return json.loads(row["payload_json"])
        return {
            "solver_id": solver_id,
            "display_name": f"Solver-{solver_id[:6]}",
            "solved_katas": [],
            "style_vectors": [],  # last 12 proof embeddings for RM3 profile
            "votes": {},  # solution_id -> {"best_practice": 0|1, "clever": 0|1}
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

    # --- Verified Solutions & Canonical Grouping ---

    def _list_raw_solutions(self, kata_id: str) -> list[dict[str, Any]]:
        if self.backend == "firestore":
            return [d.to_dict() for d in self._fs_col("solutions").where("kata_id", "==", kata_id).stream()]
        assert self._conn is not None
        rows = self._conn.execute(
            "SELECT payload_json FROM solutions WHERE kata_id = ? ORDER BY created_at ASC",
            (kata_id,),
        ).fetchall()
        return [json.loads(r["payload_json"]) for r in rows]

    def _get_solution_by_id(self, solution_id: str) -> dict[str, Any] | None:
        if self.backend == "firestore":
            doc = self._fs_col("solutions").document(solution_id).get()
            return doc.to_dict() if doc.exists else None
        assert self._conn is not None
        row = self._conn.execute("SELECT payload_json FROM solutions WHERE id = ?", (solution_id,)).fetchone()
        return json.loads(row["payload_json"]) if row else None

    def _save_solution_doc(self, doc: dict[str, Any]) -> None:
        now = time.time()
        if self.backend == "firestore":
            self._fs_col("solutions").document(doc["id"]).set(doc)
        else:
            assert self._conn is not None
            self._conn.execute(
                "INSERT INTO solutions(id, kata_id, canonical_hash, payload_json, created_at) VALUES (?, ?, ?, ?, ?) "
                "ON CONFLICT(id) DO UPDATE SET payload_json = excluded.payload_json",
                (doc["id"], doc["kata_id"], doc["canonical_hash"], json.dumps(doc), now),
            )
            self._conn.commit()

    def record_verified_submission(
        self,
        *,
        kata_id: str,
        theorem_signature: str,
        solver_id: str,
        author_label: str,
        lean_body: str,
        fitch_tree: dict[str, Any],
        metrics: dict[str, Any],
        embedding: np.ndarray,
        embedding_source: str,
        rubric: dict[str, Any],
        commentary: str = "",
        channel: str = "web",
    ) -> dict[str, Any]:
        """Store or canonically group a kernel-verified solution and update solver + RACE density."""
        with self._lock:
            _, canon_hash = canonicalize_proof(lean_body)
            vec_list = [round(float(x), 6) for x in embedding.ravel()]

            # Update global solver-density RACE sketch (for sublinear swarm damping)
            self._density_sketch.insert(embedding, weight=1.0)
            self._save_density_sketch()

            # Update solver profile (unlock gallery for kata_id + append rolling style vector)
            profile = self.get_solver(solver_id)
            if author_label and author_label.strip():
                profile["display_name"] = author_label.strip()[:40]
            if kata_id not in profile["solved_katas"]:
                profile["solved_katas"].append(kata_id)
            vecs = list(profile.get("style_vectors") or [])
            vecs.append(vec_list)
            profile["style_vectors"] = vecs[-12:]
            self.save_solver(profile)

            # Check if an alpha-equivalent canonical solution already exists for this Kata
            existing = None
            for sol in self._list_raw_solutions(kata_id):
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
                return existing

            sol_id = f"sol_{uuid.uuid4().hex[:12]}"
            sketches = SolutionRatingSketches(self.lsh)
            doc = {
                "id": sol_id,
                "kata_id": kata_id,
                "canonical_hash": canon_hash,
                "author_label": profile["display_name"],
                "solver_ids": [solver_id],
                "solver_count": 1,
                "lean_body": lean_body,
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
            return doc

    def vote_solution(
        self,
        *,
        solution_id: str,
        solver_id: str,
        axis: str,
        value: float = 1.0,
    ) -> dict[str, Any]:
        """Record a solver's Best Practice or Clever vote into the solution's RACE sketch."""
        with self._lock:
            sol = self._get_solution_by_id(solution_id)
            if sol is None:
                raise KeyError(f"Unknown solution {solution_id!r}")
            profile = self.get_solver(solver_id)
            if sol["kata_id"] not in set(profile.get("solved_katas") or ()):
                raise PermissionError("Solve and verify this Kata before voting on solutions.")

            # Compute voter's RM3 style coordinate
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
        kata_id: str,
        viewer_id: str,
        axis: str = "balanced",  # "best_practice" | "clever" | "balanced"
        mmr_lambda: float = 0.72,
        limit: int = 20,
        require_solved: bool = True,
        override_style_vec: np.ndarray | None = None,
    ) -> dict[str, Any]:
        """Return viewer-matched RACE + RM3 + MMR ranked Solutions Gallery."""
        profile = self.get_solver(viewer_id)
        is_solved = kata_id in set(profile.get("solved_katas") or ())
        if require_solved and not is_solved:
            return {
                "kata_id": kata_id,
                "unlocked": False,
                "solutions": [],
                "message": "Verify a complete Lean 4 proof (0 sorry) to unlock the Solutions Gallery.",
            }

        raw_sols = self._list_raw_solutions(kata_id)
        if not raw_sols:
            return {"kata_id": kata_id, "unlocked": True, "solutions": [], "ranking_mode": "RACE+RM3+MMR"}

        # Build viewer RM3 style vector
        if override_style_vec is not None:
            viewer_vec = override_style_vec
        else:
            own_vecs = [np.asarray(v, dtype=np.float64) for v in (profile.get("style_vectors") or ())]
            # Pull upvoted solution embeddings as pseudo-relevant neighborhood for RM3
            nb_vecs: list[tuple[np.ndarray, float]] = []
            votes_map = profile.get("votes") or {}
            for s in raw_sols:
                sv = votes_map.get(s["id"]) or {}
                score_w = float(sv.get("best_practice", 0.0)) + float(sv.get("clever", 0.0))
                if score_w > 0:
                    nb_vecs.append((np.asarray(s["embedding"], dtype=np.float64), score_w))
            if own_vecs or nb_vecs:
                viewer_vec = rm3_viewer_profile(own_vecs, nb_vecs, gamma=0.35)
            else:
                # Cold-start: uniform centroid across available solutions
                viewer_vec = rm3_viewer_profile([np.asarray(s["embedding"], dtype=np.float64) for s in raw_sols], gamma=0.0)

        candidates: list[RankedCandidate] = []
        for sol in raw_sols:
            sketches = SolutionRatingSketches.from_dict(sol["sketches"], lsh=self.lsh)
            bp = sketches.rating_for_viewer(axis="best_practice", viewer_style_vec=viewer_vec)
            cl = sketches.rating_for_viewer(axis="clever", viewer_style_vec=viewer_vec)
            rel = bp if axis == "best_practice" else (cl if axis == "clever" else 0.5 * (bp + cl))
            emb = np.asarray(sol["embedding"], dtype=np.float64)
            candidates.append(
                RankedCandidate(
                    solution_id=sol["id"],
                    relevance=rel,
                    embedding=emb,
                    metadata={
                        "doc": sol,
                        "best_practice_rating": round(bp, 4),
                        "clever_rating": round(cl, 4),
                        "raw_votes": sketches.raw_votes,
                    },
                )
            )

        reranked = mmr_rerank(candidates, lam=mmr_lambda, limit=limit)
        viewer_votes = profile.get("votes") or {}
        items = []
        for cand, mmr_score in reranked:
            doc = cand.metadata["doc"]
            items.append({
                "id": doc["id"],
                "author_label": doc["author_label"],
                "solver_count": doc.get("solver_count", 1),
                "lean_body": doc["lean_body"],
                "fitch_tree": doc["fitch_tree"],
                "metrics": doc["metrics"],
                "commentary": doc.get("commentary", ""),
                "rubric": doc.get("rubric", {}),
                "matched_ratings": {
                    "best_practice": cand.metadata["best_practice_rating"],
                    "clever": cand.metadata["clever_rating"],
                    "mmr_score": round(mmr_score, 4),
                },
                "raw_votes": cand.metadata["raw_votes"],
                "viewer_votes": viewer_votes.get(doc["id"], {}),
            })

        return {
            "kata_id": kata_id,
            "unlocked": True,
            "axis": axis,
            "mmr_lambda": mmr_lambda,
            "ranking_engine": "RACE-LSH-KDE + RM3 + MMR",
            "local_neighborhood_density": round(self._density_sketch.query(viewer_vec), 3),
            "solutions": items,
        }

    def seed_curated_solutions(self, embed_fn: Any) -> int:
        """Populate initial multi-style reference solutions on a fresh store so galleries are rich immediately."""
        seeded = 0
        for spec in CURATED_KATAS:
            if self._list_raw_solutions(spec.id):
                continue
            for idx, seed in enumerate(spec.seeds):
                fitch_obj = lean_to_fitch(seed.lean_body, theorem_signature=spec.theorem_signature)
                vec, src = embed_fn(
                    lean_body=seed.lean_body,
                    fitch_summary=seed.commentary,
                    commentary=seed.commentary,
                    channel="mcp" if seed.style_cluster == "agent_golf" else "web",
                )
                solver_id = f"seed_{seed.style_cluster}_{spec.id}_{idx}"
                sol = self.record_verified_submission(
                    kata_id=spec.id,
                    theorem_signature=spec.theorem_signature,
                    solver_id=solver_id,
                    author_label=seed.author_label,
                    lean_body=seed.lean_body,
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
                # Seed representative votes from matching style neighborhood
                for _ in range(seed.initial_bp_votes):
                    self.vote_solution(solution_id=sol["id"], solver_id=solver_id, axis="best_practice", value=1.0)
                for _ in range(seed.initial_clever_votes):
                    self.vote_solution(solution_id=sol["id"], solver_id=solver_id, axis="clever", value=1.0)
                seeded += 1
        return seeded
