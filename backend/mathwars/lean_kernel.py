"""Lean 4 kernel & stateful `lean-beam` broker client for MathWars.

Implements `leanprover/lean-beam`'s primary-documented workflows without scratch-file anti-patterns:
- Per-Sequent immutable baseline workspace modules (`MathWarsLib/Sequents/<theorem>.lean` containing
  `theorem <name> <sig> := by\n  sorry`), synced once (`lean-beam sync`) so speculative `run-at`,
  `run-at-handle`, `run-with`, `run-with-linear`, `goals`, and `release` never rewrite the baseline
  on disk or invalidate active proof-search handles (`docs/workflow/anti-patterns.md`,
  `docs/workflow/mcts-search.md`, `docs/workflow/workflow-details.md`).
- Column-0 tactic-sequence normalization (`_normalize_tactic_seq_col0`) for `--stdin` tactic probes
  at `(line=5, character=2)` (`docs/workflow/lean-run-at-semantics.md` §4).
- Typed `Beam/Output.lean` response decoding (`runAtMessageJson` `{"severity", "text"}`,
  `proofStateJson` `{"goals": [...]}`, `next_handle`, and `documentVersionMismatch` resync).
- Process-local bounded `state_id -> beam_handle` table with explicit `lean-beam release` on LRU
  eviction and dead-end branches (keeping process-epoch-bound `Broker.Handle` tokens out of durable
  Firestore `CvRDT` documents).
- Separate `MathWarsLib/CommitCheck.lean` module for final committed proof confirmation
  (`lean-beam sync --diagnostics all` + `#print axioms` subset check against
  `{propext, Classical.choice, Quot.sound}`, falling back cleanly to direct `LEAN_PATH` `lean --json`
  when `lean-beam` is absent; `docs/workflow/commit-speculative.md`,
  `docs/workflow/trust-and-validation.md`).
- Native `lean-beam workspace-symbols` lookup merged with `MathWarsLib` declaration signatures.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import threading
import time
from collections import OrderedDict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .lean_lexer import (
    has_lean_ident_token,
    parse_lean_declarations,
    sanitize_ascii_ident,
    tokenize_lean,
)
from .mathjson import enrich_beam_proof_state, parse_lean_unsolved_goals_to_beam

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

_FORBIDDEN_IDENT_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "native_decide",
)


@dataclass(frozen=True)
class KernelDiagnostic:
    """One structured Lean 4 diagnostic mapped back to both Lean line and Fitch cell ID."""

    line: int
    col: int
    severity: str
    message: str
    fitch_line_id: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "line": self.line,
            "col": self.col,
            "severity": self.severity,
            "message": self.message,
            "fitch_line_id": self.fitch_line_id,
        }


@dataclass(frozen=True)
class VerificationResult:
    """Authoritative Lean 4 kernel outcome + `lean-beam` `ProofState` (`goals`) + `try_this` actions."""

    verified: bool
    kernel_available: bool
    elapsed_ms: int
    axioms: tuple[str, ...] = ()
    constructive: bool = False
    diagnostics: tuple[KernelDiagnostic, ...] = ()
    goal_summary: str = ""
    proof_state: dict[str, Any] | None = None
    try_this: tuple[str, ...] = ()
    beam_handle: dict[str, Any] | None = None
    raw_output: str = ""
    error_reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        ps = self.proof_state if self.proof_state is not None else parse_lean_unsolved_goals_to_beam(self.goal_summary)
        return {
            "verified": self.verified,
            "kernel_available": self.kernel_available,
            "elapsed_ms": self.elapsed_ms,
            "axioms": list(self.axioms),
            "constructive": self.constructive,
            "diagnostics": [d.to_dict() for d in self.diagnostics],
            "goal_summary": self.goal_summary,
            "proof_state": ps,
            "try_this": list(self.try_this),
            "error_reason": self.error_reason,
        }


@dataclass(frozen=True)
class _SequentBaseline:
    """Immutable synced `lean-beam` workspace module holding `theorem <name> <sig> := by\n  sorry`."""

    rel_path: str
    theorem_signature: str
    version: int
    sorry_line_0: int = 5
    sorry_col_0: int = 2


def _direct_toolchain_bin_dirs() -> list[str]:
    """Locate concrete Lean toolchain `bin` directories ahead of `elan` proxy shims."""
    dirs: list[str] = []
    for elan_root in (
        Path(os.environ.get("ELAN_HOME", "/opt/elan")),
        Path("/opt/elan"),
        Path.home() / ".elan",
        Path("/root/.elan"),
    ):
        tc_dir = elan_root / "toolchains"
        if tc_dir.is_dir():
            for child in sorted(tc_dir.iterdir(), reverse=True):
                b = child / "bin"
                if (b / "lean").is_file():
                    dirs.append(str(b))
    dirs.extend(
        [
            str(Path.home() / ".elan" / "bin"),
            "/opt/elan/bin",
            "/root/.elan/bin",
            "/usr/local/bin",
        ]
    )
    return dirs


def find_lean_binaries() -> tuple[str | None, str | None, str | None]:
    """Locate `(lake, lean, lean_beam)` preferring direct toolchain binaries over elan shims."""
    extra = _direct_toolchain_bin_dirs()
    path_env = os.environ.get("PATH", "")
    search_path = os.pathsep.join([*extra, path_env])
    return (
        shutil.which("lake", path=search_path),
        shutil.which("lean", path=search_path),
        shutil.which("lean-beam", path=search_path),
    )


def static_check_proof_body(tactic_body: str, *, allow_sorry: bool = False) -> list[str]:
    """Fast token-stream pre-check (`tokenize_lean`) blocking escape hatches before invoking Lean."""
    if len(tactic_body or "") > 16_000:
        return ["Proof body exceeds 16,000 character limit."]
    toks = tokenize_lean(tactic_body or "")
    if not toks:
        return ["Proof body is empty."]

    present_idents = {t.val for t in toks if t.kind == "IDENT"}
    errors: list[str] = []
    for label in _FORBIDDEN_IDENT_TOKENS:
        if allow_sorry and label == "sorry":
            continue
        if label in present_idents:
            errors.append(f"Forbidden construct in proof body: `{label}`.")

    has_meta_io = False
    for idx, t in enumerate(toks):
        if t.kind == "CMD" and t.val in ("#eval", "#reduce"):
            has_meta_io = True
            break
        if t.kind == "IDENT" and (t.val == "run_cmd" or t.val.startswith("IO.")):
            has_meta_io = True
            break
        if (
            t.kind == "IDENT"
            and t.val == "set_option"
            and idx + 1 < len(toks)
            and toks[idx + 1].val.startswith("debug")
        ):
            has_meta_io = True
            break
    if has_meta_io:
        errors.append("Forbidden construct in proof body: `meta/IO`.")
    return errors


def _normalize_tactic_seq_col0(tactic_body: str) -> str:
    """Align top-level sibling tactics at column `0` while preserving relative block indentation.

    Per `lean-beam`'s `docs/workflow/lean-run-at-semantics.md` §4, tactic probes run inside the
    proof (`Lean.Parser.Tactic.tacticSeq`) with the first tactic's column as `0` and more-indented
    lines continuing nested `have ... := by`, `calc`, or bullet blocks.
    """
    lines = [ln.rstrip() for ln in (tactic_body or "").splitlines()]
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    if not lines:
        return "sorry"
    min_indent = min((len(ln) - len(ln.lstrip(" ")) for ln in lines if ln.strip()), default=0)
    out = [(ln[min_indent:] if ln.strip() else "") for ln in lines]
    return "\n".join(out)


def _strip_trailing_open_sorry(col0_tactic_seq: str) -> tuple[str, bool]:
    """If a col-0 tactic sequence ends with a top-level `sorry`, strip it so `run-at` exposes the open `ProofState`."""
    lines = col0_tactic_seq.splitlines()
    if lines and lines[-1].strip() == "sorry" and not lines[-1].startswith(" "):
        prefix = "\n".join(lines[:-1]).strip()
        if prefix:
            return prefix, True
    return col0_tactic_seq, False


def assemble_sequent_baseline_source(
    *,
    theorem_name: str,
    theorem_signature: str,
    imports: tuple[str, ...] = ("MathWarsLib",),
) -> tuple[str, int, int]:
    """Assemble immutable per-Sequent placeholder module (`sorry` at 0-based `(line, col=2)`)."""
    import_lines = [f"import {imp}" for imp in imports]
    header_lines = [
        *import_lines,
        "",
        "open MathWars MathWars.Fitch",
        "",
        f"theorem {theorem_name} {theorem_signature} := by",
    ]
    sorry_line_0 = len(header_lines)
    source = "\n".join([*header_lines, "  sorry", ""])
    return source, sorry_line_0, 2


def assemble_verification_file(
    *,
    theorem_name: str,
    theorem_signature: str,
    tactic_body: str,
    imports: tuple[str, ...] = ("MathWarsLib",),
) -> tuple[str, int]:
    """Assemble locked Lean 4 commit-confirmation file and return `(source_text, body_start_line_1indexed)`."""
    import_lines = [f"import {imp}" for imp in imports]
    header_lines = [
        *import_lines,
        "",
        "open MathWars MathWars.Fitch",
        "",
        f"theorem {theorem_name} {theorem_signature} := by",
    ]
    body_start_line = len(header_lines) + 1
    raw_body_lines = (tactic_body or "").splitlines()
    min_indent = min((len(ln) - len(ln.lstrip(" ")) for ln in raw_body_lines if ln.strip()), default=0)
    pad = " " * max(0, 2 - min_indent)
    body_lines = [(pad + ln if ln.strip() else ln) for ln in raw_body_lines]
    footer_lines = [
        "",
        f"#print axioms {theorem_name}",
    ]
    source = "\n".join([*header_lines, *body_lines, *footer_lines]) + "\n"
    return source, body_start_line


def _summarize_proof_state(ps: dict[str, Any]) -> str:
    goals = ps.get("goals") or []
    if not goals:
        return ""
    chunks: list[str] = []
    for g in goals[:4]:
        hyps = ", ".join(f"{' '.join(h.get('names') or [])} : {h.get('type', '')}" for h in (g.get("hyps") or [])[:6])
        prefix = g.get("goalPrefix") or g.get("goal_prefix") or "⊢ "
        target = g.get("target") or ""
        chunks.append(f"{hyps}\n{prefix}{target}".strip())
    return "\n\n".join(chunks)[:1600]


class LeanKernelVerifier:
    """Stateful `lean-beam` workspace client + independent `#print axioms` commit verifier."""

    def __init__(
        self,
        *,
        lean_env_dir: Path,
        timeout_s: float = 15.0,
        max_cached_handles: int = 128,
    ) -> None:
        self.lean_env_dir = Path(lean_env_dir).resolve()
        self.timeout_s = float(timeout_s)
        self.max_cached_handles = max(8, int(max_cached_handles))
        self._beam_daemon_proc: subprocess.Popen[str] | None = None
        self._daemon_lock = threading.Lock()
        self._baseline_lock = threading.Lock()
        self._commit_lock = threading.Lock()
        self._handle_lock = threading.Lock()
        self._baselines: dict[str, _SequentBaseline] = {}
        self._state_handles: OrderedDict[str, dict[str, Any]] = OrderedDict()
        self._cached_static_symbols: list[dict[str, str]] | None = None

    def _clean_lean_env(self, home_dir: Path | None = None) -> dict[str, str]:
        """Build a minimal secret-free child process environment with `LEAN_PATH` set directly."""
        bin_dirs = _direct_toolchain_bin_dirs()
        env: dict[str, str] = {
            "PATH": os.pathsep.join([*bin_dirs, "/usr/bin", "/bin"]),
            "HOME": str(home_dir or self.lean_env_dir),
            "ELAN_HOME": os.environ.get("ELAN_HOME", "/opt/elan"),
            "LANG": "C.UTF-8",
            "BEAM_PROGRESS": "0",
        }
        olean_dirs: list[str] = []
        for candidate in (
            self.lean_env_dir / ".lake" / "build" / "lib" / "lean",
            self.lean_env_dir / ".lake" / "build" / "lib",
        ):
            if candidate.is_dir():
                olean_dirs.append(str(candidate))
        if olean_dirs:
            env["LEAN_PATH"] = os.pathsep.join(olean_dirs)
        return env

    def _ensure_beam_daemon(self, beam_bin: str, env: dict[str, str]) -> bool:
        """Ensure a single warm `lean-beam --root <lean_env_dir> serve` owner is active."""
        with self._daemon_lock:
            try:
                status_p = subprocess.run(
                    [beam_bin, "--root", str(self.lean_env_dir), "status"],
                    cwd=str(self.lean_env_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=2.0,
                    check=False,
                )
                if status_p.returncode == 0 and '"running"' in status_p.stdout:
                    return True
                if self._beam_daemon_proc is None or self._beam_daemon_proc.poll() is not None:
                    self._beam_daemon_proc = subprocess.Popen(
                        [beam_bin, "--root", str(self.lean_env_dir), "serve"],
                        cwd=str(self.lean_env_dir),
                        env=env,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        text=True,
                    )
                    for _ in range(20):
                        time.sleep(0.15)
                        chk = subprocess.run(
                            [beam_bin, "--root", str(self.lean_env_dir), "status"],
                            cwd=str(self.lean_env_dir),
                            env=env,
                            capture_output=True,
                            text=True,
                            timeout=1.5,
                            check=False,
                        )
                        if chk.returncode == 0 and '"running"' in chk.stdout:
                            return True
            except Exception:
                return False
            return False

    def _ensure_sequent_baseline(
        self,
        *,
        beam_bin: str,
        env: dict[str, str],
        theorem_name: str,
        theorem_signature: str,
        force_resync: bool = False,
    ) -> _SequentBaseline | None:
        """Ensure immutable `MathWarsLib/Sequents/<theorem>.lean` (`:= by sorry`) is synced once."""
        if not self.lean_env_dir.is_dir():
            return None
        safe_name = sanitize_ascii_ident(theorem_name or "sequent") or "sequent"
        rel_path = f"MathWarsLib/Sequents/{safe_name}.lean"
        abs_path = self.lean_env_dir / rel_path
        expected_src, sorry_line_0, sorry_col_0 = assemble_sequent_baseline_source(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
        )

        with self._baseline_lock:
            cached = self._baselines.get(theorem_name)
            if (
                cached is not None
                and not force_resync
                and cached.theorem_signature == theorem_signature
                and abs_path.is_file()
            ):
                return cached

            if not self._ensure_beam_daemon(beam_bin, env):
                return None

            abs_path.parent.mkdir(parents=True, exist_ok=True)
            if not abs_path.is_file() or abs_path.read_text(encoding="utf-8") != expected_src:
                abs_path.write_text(expected_src, encoding="utf-8")

            sync_p = subprocess.run(
                [beam_bin, "--root", str(self.lean_env_dir), "sync", rel_path],
                cwd=str(self.lean_env_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=max(25.0, self.timeout_s),
                check=False,
            )
            if sync_p.returncode != 0 or not sync_p.stdout.strip():
                return None
            outer = json.loads(sync_p.stdout)
            if not outer.get("ok", True):
                return None
            res = outer.get("result") if isinstance(outer.get("result"), dict) else outer
            baseline = _SequentBaseline(
                rel_path=rel_path,
                theorem_signature=theorem_signature,
                version=int(res.get("version", 1)),
                sorry_line_0=sorry_line_0,
                sorry_col_0=sorry_col_0,
            )
            self._baselines[theorem_name] = baseline
            return baseline

    def warmup(self, sequents: list[dict[str, Any]] | None = None) -> None:
        """Pre-warm `lean-beam serve`, `MathWarsLib/CommitCheck.lean`, and Sequent baselines."""
        _, _, beam_bin = find_lean_binaries()
        if not beam_bin or not self.lean_env_dir.is_dir():
            return
        env = self._clean_lean_env()
        if not self._ensure_beam_daemon(beam_bin, env):
            return
        self._verify_commit_via_beam(
            beam_bin=beam_bin,
            theorem_name="_beam_commit_warmup",
            theorem_signature=": True",
            tactic_body="  trivial",
            line_to_fitch_id={},
            allow_sorry=False,
        )
        for seq in (sequents or ())[:4]:
            if seq.get("theorem_name") and seq.get("theorem_signature"):
                self._ensure_sequent_baseline(
                    beam_bin=beam_bin,
                    env=env,
                    theorem_name=str(seq["theorem_name"]),
                    theorem_signature=str(seq["theorem_signature"]),
                )

    def status(self) -> dict[str, Any]:
        lake, lean, beam = find_lean_binaries()
        olean_dir = self.lean_env_dir / ".lake" / "build" / "lib" / "lean"
        has_olean = olean_dir.is_dir() or (self.lean_env_dir / ".lake" / "build" / "lib").is_dir()
        return {
            "available": bool(lean or lake),
            "lake": lake,
            "lean": lean,
            "lean_beam": beam,
            "lean_env_dir": str(self.lean_env_dir),
            "precompiled_oleans": has_olean,
        }

    # --- Stateful MCTS Handle Table (`run-at-handle` / `run-with` / `release`) ---

    def get_state_handle(self, state_id: str) -> dict[str, Any] | None:
        with self._handle_lock:
            h = self._state_handles.get(state_id)
            if h is not None:
                self._state_handles.move_to_end(state_id)
            return h

    def put_state_handle(self, state_id: str, beam_handle: dict[str, Any] | None) -> None:
        if not state_id or not beam_handle or not beam_handle.get("handle"):
            return
        evicted: list[dict[str, Any]] = []
        with self._handle_lock:
            old = self._state_handles.pop(state_id, None)
            if old and old != beam_handle:
                evicted.append(old)
            self._state_handles[state_id] = beam_handle
            while len(self._state_handles) > self.max_cached_handles:
                _, oldest = self._state_handles.popitem(last=False)
                evicted.append(oldest)
        for eh in evicted:
            self.release_beam_handle(eh)

    def drop_state_handle(self, state_id: str) -> None:
        with self._handle_lock:
            old = self._state_handles.pop(state_id, None)
        if old:
            self.release_beam_handle(old)

    def release_beam_handle(self, beam_handle: dict[str, Any] | None) -> bool:
        """Explicitly release a preserved `lean-beam` handle (`docs/workflow/mcts-search.md` §5)."""
        if not beam_handle or not isinstance(beam_handle, dict):
            return False
        rel_path = beam_handle.get("rel_path")
        raw_handle = beam_handle.get("handle")
        if not rel_path or not raw_handle:
            return False
        _, _, beam_bin = find_lean_binaries()
        if not beam_bin or not self.lean_env_dir.is_dir():
            return False
        env = self._clean_lean_env()
        try:
            proc = subprocess.run(
                [beam_bin, "--root", str(self.lean_env_dir), "release", str(rel_path), "-"],
                cwd=str(self.lean_env_dir),
                env=env,
                input=json.dumps(raw_handle),
                capture_output=True,
                text=True,
                timeout=2.0,
                check=False,
            )
            return proc.returncode == 0
        except Exception:
            return False

    # --- Workspace Symbols (`lean-beam workspace-symbols` + `MathWarsLib` signatures) ---

    def _static_mathwars_symbols(self) -> list[dict[str, str]]:
        if self._cached_static_symbols is None:
            syms: list[dict[str, str]] = []
            for mod_file, ns_prefix in (
                (self.lean_env_dir / "MathWarsLib" / "Basic.lean", "MathWars."),
                (self.lean_env_dir / "MathWarsLib" / "Fitch.lean", "MathWars.Fitch."),
            ):
                if mod_file.is_file():
                    src = mod_file.read_text(encoding="utf-8")
                    syms.extend(parse_lean_declarations(src, namespace_prefix=ns_prefix))
            self._cached_static_symbols = syms
        return self._cached_static_symbols

    def list_workspace_symbols(self, query: str = "") -> list[dict[str, str]]:
        """Query `lean-beam workspace-symbols <query>` and enrich with `MathWarsLib` type signatures."""
        static_syms = self._static_mathwars_symbols()
        static_by_name = {s["name"]: s["signature"] for s in static_syms}
        q = (query or "").strip()
        q_low = q.lower()

        matched: list[dict[str, str]] = []
        seen: set[str] = set()

        _, _, beam_bin = find_lean_binaries()
        if q and beam_bin and self.lean_env_dir.is_dir():
            env = self._clean_lean_env()
            try:
                if self._ensure_beam_daemon(beam_bin, env):
                    proc = subprocess.run(
                        [beam_bin, "--root", str(self.lean_env_dir), "workspace-symbols", q],
                        cwd=str(self.lean_env_dir),
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=2.5,
                        check=False,
                    )
                    if proc.returncode == 0 and proc.stdout.strip():
                        outer = json.loads(proc.stdout)
                        if outer.get("ok", True):
                            res = outer.get("result")
                            items = (
                                res.get("value")
                                if isinstance(res, dict) and isinstance(res.get("value"), list)
                                else (res.get("symbols") if isinstance(res, dict) else res)
                            )
                            if isinstance(items, list):
                                for it in items:
                                    if not isinstance(it, dict) or not it.get("name"):
                                        continue
                                    nm = str(it["name"])
                                    if nm in seen or "_beam_" in nm or "Sequents." in nm:
                                        continue
                                    seen.add(nm)
                                    sig = static_by_name.get(nm) or str(
                                        it.get("detail") or it.get("containerName") or "workspace symbol"
                                    )
                                    matched.append({"name": nm, "signature": sig})
                                    if len(matched) >= 8:
                                        return matched
            except Exception:
                pass

        for s in static_syms:
            if s["name"] in seen:
                continue
            if not q_low or q_low in s["name"].lower() or q_low in s["signature"].lower():
                seen.add(s["name"])
                matched.append(s)
                if len(matched) >= 8:
                    break
        return matched

    # --- Typed `Beam/Output.lean` `runAtResultJson` Decoder ---

    def _decode_run_at_payload(
        self,
        *,
        stdout_text: str,
        rel_path: str,
        elapsed_ms: int,
        focus_fitch_id: str | None = None,
        focus_line: int = 1,
        has_stripped_open_sorry: bool = False,
    ) -> tuple[VerificationResult | None, bool]:
        """Decode `lean-beam run-at` / `run-at-handle` / `run-with` JSON (`Beam/Output.lean:187`).

        Returns `(result_or_none, needs_version_resync)`.
        """
        outer = json.loads(stdout_text)
        if outer.get("ok") is False:
            err = outer.get("error") or {}
            data = err.get("data") if isinstance(err.get("data"), dict) else {}
            if err.get("code") == "contentModified" and data.get("reason") == "documentVersionMismatch":
                return None, True
            return None, False

        res = outer.get("result") if isinstance(outer.get("result"), dict) else outer
        ok = bool(res.get("success", True))
        raw_msgs = res.get("messages") or []
        diags: list[KernelDiagnostic] = []
        try_this: list[str] = []
        uses_sorry_msg = False

        for m in raw_msgs:
            if isinstance(m, dict):
                raw_sev = str(m.get("severity") or "information").lower()
                txt = str(m.get("text") or "").strip()
            else:
                raw_sev = "error" if not ok else "info"
                txt = str(m).strip()
            if not txt:
                continue
            sev = "info" if raw_sev == "information" else raw_sev
            if "uses 'sorry'" in txt or "uses `sorry`" in txt:
                uses_sorry_msg = True
            for tt in _extract_try_this(txt):
                if tt not in try_this:
                    try_this.append(tt)
            diags.append(
                KernelDiagnostic(
                    line=focus_line if sev == "error" else 0,
                    col=1,
                    severity=sev,
                    message=txt,
                    fitch_line_id=focus_fitch_id if sev == "error" else None,
                )
            )

        ps = enrich_beam_proof_state(res.get("proof_state"))
        goal_summary = _summarize_proof_state(ps)
        next_h = res.get("next_handle")
        goals_empty = len(ps.get("goals") or []) == 0
        verified = ok and goals_empty and (not has_stripped_open_sorry) and (not uses_sorry_msg)
        err_reason = ""
        if not ok:
            first_err = next((d.message for d in diags if d.severity == "error"), "")
            err_reason = first_err or "tactic failed"
        elif not verified:
            err_reason = "proof incomplete (open goals remain)"

        return (
            VerificationResult(
                verified=verified,
                kernel_available=True,
                elapsed_ms=elapsed_ms,
                diagnostics=tuple(diags),
                goal_summary=goal_summary,
                proof_state=ps,
                try_this=tuple(try_this),
                beam_handle={"rel_path": rel_path, "handle": next_h} if next_h else None,
                error_reason=err_reason,
            ),
            False,
        )

    # --- Speculative Step & Branch Probing (`run-at`, `run-at-handle`, `run-with`, `run-with-linear`) ---

    def beam_branch_probe(
        self,
        *,
        theorem_name: str,
        theorem_signature: str,
        prefix_tactic_body: str,
        candidate_tactic: str,
        parent_handle: dict[str, Any] | None = None,
        linear: bool = False,
        allow_sorry: bool = False,
    ) -> VerificationResult:
        """Probe one speculative tactic step via stateful `lean-beam` (`run-at-handle` / `run-with`),
        keeping the Sequent baseline module untouched on disk so preserved handles stay valid.
        """
        _, _, beam_bin = find_lean_binaries()
        static_errs = static_check_proof_body(candidate_tactic, allow_sorry=allow_sorry)
        if static_errs:
            return VerificationResult(
                verified=False,
                kernel_available=bool(beam_bin),
                elapsed_ms=0,
                diagnostics=tuple(KernelDiagnostic(line=1, col=1, severity="error", message=m) for m in static_errs),
                proof_state={"goals": []},
                error_reason=static_errs[0],
            )

        if beam_bin and self.lean_env_dir.is_dir():
            t0 = time.monotonic()
            env = self._clean_lean_env()
            root_arg = str(self.lean_env_dir)

            # 1. Continue directly from a preserved parent `ProofSnapshot` handle via `--handle-file` + `--stdin`
            if (
                parent_handle
                and isinstance(parent_handle, dict)
                and parent_handle.get("rel_path")
                and parent_handle.get("handle")
            ):
                rel = str(parent_handle["rel_path"])
                col0_cand, stripped_sorry = _strip_trailing_open_sorry(_normalize_tactic_seq_col0(candidate_tactic))
                cmd_verb = "run-with-linear" if linear else "run-with"
                try:
                    if self._ensure_beam_daemon(beam_bin, env):
                        with tempfile.NamedTemporaryFile(
                            mode="w", suffix=".handle.json", encoding="utf-8", delete=True
                        ) as hf:
                            json.dump(parent_handle["handle"], hf)
                            hf.flush()
                            proc = subprocess.run(
                                [beam_bin, "--root", root_arg, cmd_verb, rel, "--handle-file", hf.name, "--stdin"],
                                cwd=root_arg,
                                env=env,
                                input=col0_cand,
                                capture_output=True,
                                text=True,
                                timeout=min(8.0, self.timeout_s),
                                check=False,
                            )
                        if proc.returncode == 0 and proc.stdout.strip():
                            decoded, _ = self._decode_run_at_payload(
                                stdout_text=proc.stdout,
                                rel_path=rel,
                                elapsed_ms=int((time.monotonic() - t0) * 1000),
                                has_stripped_open_sorry=stripped_sorry,
                            )
                            if decoded is not None:
                                return decoded
                except Exception:
                    pass

            # 2. Mint a preserved handle from the immutable per-Sequent baseline via `run-at-handle --stdin`
            combined_raw = (
                f"{_normalize_tactic_seq_col0(prefix_tactic_body)}\n{_normalize_tactic_seq_col0(candidate_tactic)}"
                if prefix_tactic_body.strip()
                else _normalize_tactic_seq_col0(candidate_tactic)
            )
            col0_seq, stripped_sorry = _strip_trailing_open_sorry(combined_raw)
            for attempt in range(2):
                baseline = self._ensure_sequent_baseline(
                    beam_bin=beam_bin,
                    env=env,
                    theorem_name=theorem_name,
                    theorem_signature=theorem_signature,
                    force_resync=(attempt > 0),
                )
                if baseline is None:
                    break
                try:
                    run_p = subprocess.run(
                        [
                            beam_bin,
                            "--root",
                            root_arg,
                            "run-at-handle",
                            baseline.rel_path,
                            str(baseline.version),
                            str(baseline.sorry_line_0),
                            str(baseline.sorry_col_0),
                            "--stdin",
                        ],
                        cwd=root_arg,
                        env=env,
                        input=col0_seq,
                        capture_output=True,
                        text=True,
                        timeout=min(8.0, self.timeout_s),
                        check=False,
                    )
                    if run_p.returncode == 0 and run_p.stdout.strip():
                        decoded, needs_resync = self._decode_run_at_payload(
                            stdout_text=run_p.stdout,
                            rel_path=baseline.rel_path,
                            elapsed_ms=int((time.monotonic() - t0) * 1000),
                            has_stripped_open_sorry=stripped_sorry,
                        )
                        if needs_resync and attempt == 0:
                            continue
                        if decoded is not None:
                            return decoded
                except Exception:
                    break

        combined_body = (
            f"{prefix_tactic_body.rstrip()}\n  {candidate_tactic}"
            if prefix_tactic_body.strip()
            else f"  {candidate_tactic}"
        )
        return self.verify(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
            tactic_body=combined_body,
            allow_sorry=True,
        )

    def probe_draft_sheet(
        self,
        *,
        theorem_name: str,
        theorem_signature: str,
        tactic_body: str,
        line_to_fitch_id: dict[int, str],
        focus_body_line: int | None = None,
    ) -> VerificationResult:
        """Speculative row-edit probe: runs `lean-beam run-at --stdin` against the immutable Sequent
        baseline (zero disk writes, parallelizable, zero handle invalidation).
        """
        _, _, beam_bin = find_lean_binaries()
        static_errs = static_check_proof_body(tactic_body, allow_sorry=True)
        if static_errs:
            return VerificationResult(
                verified=False,
                kernel_available=bool(beam_bin),
                elapsed_ms=0,
                diagnostics=tuple(KernelDiagnostic(line=1, col=1, severity="error", message=m) for m in static_errs),
                proof_state={"goals": []},
                error_reason=static_errs[0],
            )

        if beam_bin and self.lean_env_dir.is_dir():
            t0 = time.monotonic()
            env = self._clean_lean_env()
            root_arg = str(self.lean_env_dir)
            col0_seq, stripped_sorry = _strip_trailing_open_sorry(_normalize_tactic_seq_col0(tactic_body))
            has_any_sorry = stripped_sorry or has_lean_ident_token(col0_seq, "sorry")
            focus_fitch_id = line_to_fitch_id.get(focus_body_line) if focus_body_line is not None else None

            for attempt in range(2):
                baseline = self._ensure_sequent_baseline(
                    beam_bin=beam_bin,
                    env=env,
                    theorem_name=theorem_name,
                    theorem_signature=theorem_signature,
                    force_resync=(attempt > 0),
                )
                if baseline is None:
                    break
                try:
                    run_p = subprocess.run(
                        [
                            beam_bin,
                            "--root",
                            root_arg,
                            "run-at",
                            baseline.rel_path,
                            str(baseline.version),
                            str(baseline.sorry_line_0),
                            str(baseline.sorry_col_0),
                            "--stdin",
                        ],
                        cwd=root_arg,
                        env=env,
                        input=col0_seq,
                        capture_output=True,
                        text=True,
                        timeout=min(8.0, self.timeout_s),
                        check=False,
                    )
                    if run_p.returncode == 0 and run_p.stdout.strip():
                        decoded, needs_resync = self._decode_run_at_payload(
                            stdout_text=run_p.stdout,
                            rel_path=baseline.rel_path,
                            elapsed_ms=int((time.monotonic() - t0) * 1000),
                            focus_fitch_id=focus_fitch_id,
                            focus_line=focus_body_line or 1,
                            has_stripped_open_sorry=has_any_sorry,
                        )
                        if needs_resync and attempt == 0:
                            continue
                        if decoded is not None:
                            # If an error occurred across multiple rows without a focused edit row, localize via CommitCheck
                            has_err = any(d.severity == "error" for d in decoded.diagnostics)
                            if has_err and focus_fitch_id is None and len(line_to_fitch_id) > 1:
                                break
                            return decoded
                except Exception:
                    break

        return self.verify(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
            tactic_body=tactic_body,
            line_to_fitch_id=line_to_fitch_id,
            allow_sorry=True,
        )

    # --- Committed Proof & `#print axioms` Confirmation (`MathWarsLib/CommitCheck.lean`) ---

    def _verify_commit_via_beam(
        self,
        *,
        beam_bin: str,
        theorem_name: str,
        theorem_signature: str,
        tactic_body: str,
        line_to_fitch_id: dict[int, str],
        allow_sorry: bool,
        imports: tuple[str, ...] = ("MathWarsLib",),
    ) -> VerificationResult | None:
        """Full declaration + `#print axioms` confirmation on dedicated `MathWarsLib/CommitCheck.lean`.

        Keeping `CommitCheck.lean` separate from `MathWarsLib/Sequents/<theorem>.lean` ensures
        final commit checks never invalidate active MCTS handles on Sequent baselines.
        """
        if not self.lean_env_dir.is_dir():
            return None
        t0 = time.monotonic()
        env = self._clean_lean_env()
        commit_rel = "MathWarsLib/CommitCheck.lean"
        commit_file = self.lean_env_dir / commit_rel
        root_arg = str(self.lean_env_dir)

        with self._commit_lock:
            if not self._ensure_beam_daemon(beam_bin, env):
                return None
            source, body_start_line = assemble_verification_file(
                theorem_name=theorem_name,
                theorem_signature=theorem_signature,
                tactic_body=tactic_body,
                imports=imports,
            )
            try:
                commit_file.parent.mkdir(parents=True, exist_ok=True)
                commit_file.write_text(source, encoding="utf-8")
                sync_p = subprocess.run(
                    [beam_bin, "--root", root_arg, "sync", commit_rel, "--diagnostics", "all"],
                    cwd=root_arg,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=max(25.0, self.timeout_s),
                    check=False,
                )
                if sync_p.returncode != 0 or not sync_p.stdout.strip():
                    return None
                sync_outer = json.loads(sync_p.stdout)
                if not sync_outer.get("ok", True):
                    return None
                res = sync_outer.get("result") if isinstance(sync_outer.get("result"), dict) else sync_outer
                diag_block = res.get("diagnostics") or {}
                items = diag_block.get("items") or []
                readiness = res.get("readiness") or {}

                diags: list[KernelDiagnostic] = []
                axioms: list[str] = []
                goal_chunks: list[str] = []
                try_this: list[str] = []
                sev_map = {1: "error", 2: "warning", 3: "information", 4: "hint"}

                for it in items:
                    if not isinstance(it, dict):
                        continue
                    raw_sev = it.get("severity", "information")
                    sev = sev_map.get(raw_sev, str(raw_sev).lower())
                    if sev == "information":
                        sev = "info"
                    msg = str(it.get("message") or "").strip()
                    rng = (it.get("range") or {}).get("start") or {}
                    ln_num = int(rng.get("line", 0)) + 1
                    col_num = int(rng.get("character", 0)) + 1
                    body_line = max(0, ln_num - body_start_line + 1) if ln_num > 0 else 0

                    for tt in _extract_try_this(msg):
                        if tt not in try_this:
                            try_this.append(tt)

                    if f"'{theorem_name}' does not depend on any axioms" in msg:
                        continue
                    parsed_ax = _extract_axioms_list(msg)
                    if parsed_ax is not None:
                        axioms.extend(parsed_ax)
                        continue

                    if "unsolved goals" in msg:
                        goal_chunks.append(msg)

                    diags.append(
                        KernelDiagnostic(
                            line=body_line,
                            col=col_num,
                            severity=sev,
                            message=msg,
                            fitch_line_id=line_to_fitch_id.get(body_line),
                        )
                    )

                for bmsg in readiness.get("blocking_messages") or readiness.get("blockingMessages") or []:
                    if isinstance(bmsg, dict) and bmsg.get("message"):
                        diags.append(
                            KernelDiagnostic(
                                line=0,
                                col=0,
                                severity="error",
                                message=str(bmsg["message"]).strip(),
                            )
                        )

                goal_summary = "\n\n".join(goal_chunks)[:1600]
                proof_state = parse_lean_unsolved_goals_to_beam(goal_summary)

                uses_sorry = any("sorry" in ax.lower() for ax in axioms) or has_lean_ident_token(
                    tactic_body or "", "sorry"
                )
                bad_axioms = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
                if allow_sorry:
                    bad_axioms = [ax for ax in bad_axioms if "sorry" not in ax.lower()]

                save_ready = bool(readiness.get("save_ready", readiness.get("saveReady", True)))
                err_count = int((diag_block.get("counts") or {}).get("error", 0))
                has_error = (not save_ready) or err_count > 0 or any(d.severity == "error" for d in diags)
                if not allow_sorry and uses_sorry:
                    has_error = True
                if bad_axioms:
                    has_error = True
                    diags.append(
                        KernelDiagnostic(
                            line=0,
                            col=0,
                            severity="error",
                            message=f"Non-standard axioms used: {', '.join(bad_axioms)}",
                        )
                    )

                verified = (not has_error) and (not uses_sorry)
                err_reason = ""
                if not verified:
                    first_err = next((d.message for d in diags if d.severity == "error"), "")
                    err_reason = first_err or (
                        "proof incomplete (contains sorry)" if uses_sorry else "verification failed"
                    )

                return VerificationResult(
                    verified=verified,
                    kernel_available=True,
                    elapsed_ms=int((time.monotonic() - t0) * 1000),
                    axioms=tuple(axioms),
                    constructive=verified and ("Classical.choice" not in axioms),
                    diagnostics=tuple(diags),
                    goal_summary=goal_summary,
                    proof_state=proof_state,
                    try_this=tuple(try_this),
                    error_reason=err_reason,
                )
            except Exception:
                return None

    def verify(
        self,
        *,
        theorem_name: str,
        theorem_signature: str,
        tactic_body: str,
        line_to_fitch_id: dict[int, str] | None = None,
        allow_sorry: bool = False,
        imports: tuple[str, ...] = ("MathWarsLib",),
    ) -> VerificationResult:
        """Confirm `tactic_body` against locked `(theorem_name, theorem_signature)` + `#print axioms`."""
        t0 = time.monotonic()
        static_errs = static_check_proof_body(tactic_body, allow_sorry=allow_sorry)
        if static_errs:
            diags = tuple(KernelDiagnostic(line=1, col=1, severity="error", message=msg) for msg in static_errs)
            return VerificationResult(
                verified=False,
                kernel_available=bool(find_lean_binaries()[1] or find_lean_binaries()[0]),
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                diagnostics=diags,
                proof_state={"goals": []},
                error_reason=static_errs[0],
            )

        lake_bin, lean_bin, beam_bin = find_lean_binaries()
        if not lean_bin and not lake_bin:
            return VerificationResult(
                verified=False,
                kernel_available=False,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                diagnostics=(
                    KernelDiagnostic(
                        line=0,
                        col=0,
                        severity="error",
                        message="Lean 4 toolchain is not installed in this environment.",
                    ),
                ),
                proof_state={"goals": []},
                error_reason="lean_not_installed",
            )

        if beam_bin:
            warm = self._verify_commit_via_beam(
                beam_bin=beam_bin,
                theorem_name=theorem_name,
                theorem_signature=theorem_signature,
                tactic_body=tactic_body,
                line_to_fitch_id=line_to_fitch_id or {},
                allow_sorry=allow_sorry,
                imports=imports,
            )
            if warm is not None:
                return warm

        source, body_start_line = assemble_verification_file(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
            tactic_body=tactic_body,
            imports=imports,
        )

        with tempfile.TemporaryDirectory(prefix="mathwars_chk_") as tmp:
            tmp_path = Path(tmp)
            chk_file = tmp_path / "Submission.lean"
            chk_file.write_text(source, encoding="utf-8")

            env = self._clean_lean_env(home_dir=tmp_path)
            if lean_bin and "LEAN_PATH" in env:
                cmd = [lean_bin, "--json", str(chk_file)]
            elif lake_bin:
                cmd = [lake_bin, "env", "lean", "--json", str(chk_file)]
            else:
                cmd = [lean_bin or "lean", "--json", str(chk_file)]

            try:
                proc = subprocess.run(
                    cmd,
                    cwd=str(self.lean_env_dir) if self.lean_env_dir.is_dir() else str(tmp_path),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=self.timeout_s,
                )
            except subprocess.TimeoutExpired:
                return VerificationResult(
                    verified=False,
                    kernel_available=True,
                    elapsed_ms=int((time.monotonic() - t0) * 1000),
                    diagnostics=(
                        KernelDiagnostic(
                            line=0,
                            col=0,
                            severity="error",
                            message=f"Lean kernel check timed out after {self.timeout_s:.1f}s.",
                        ),
                    ),
                    proof_state={"goals": []},
                    error_reason="timeout",
                )

        elapsed_ms = int((time.monotonic() - t0) * 1000)
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        diags, axioms, goal_summary, try_this = _parse_lean_json_or_text(
            combined,
            body_start_line=body_start_line,
            theorem_name=theorem_name,
            line_to_fitch_id=line_to_fitch_id or {},
        )

        uses_sorry = any("sorry" in ax.lower() for ax in axioms) or has_lean_ident_token(tactic_body or "", "sorry")
        bad_axioms = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
        if allow_sorry:
            bad_axioms = [ax for ax in bad_axioms if "sorry" not in ax.lower()]
        has_error = proc.returncode != 0 or any(d.severity == "error" for d in diags)
        if not allow_sorry and uses_sorry:
            has_error = True
        if bad_axioms:
            has_error = True
            diags = (
                *diags,
                KernelDiagnostic(
                    line=0,
                    col=0,
                    severity="error",
                    message=f"Non-standard axioms used: {', '.join(bad_axioms)}",
                ),
            )

        proof_state = parse_lean_unsolved_goals_to_beam(goal_summary)
        verified = (not has_error) and (not uses_sorry)
        err_reason = ""
        if not verified:
            first_err = next((d.message for d in diags if d.severity == "error"), "")
            err_reason = first_err or ("proof incomplete (contains sorry)" if uses_sorry else "verification failed")

        return VerificationResult(
            verified=verified,
            kernel_available=True,
            elapsed_ms=elapsed_ms,
            axioms=tuple(axioms),
            constructive=verified and ("Classical.choice" not in axioms),
            diagnostics=diags,
            goal_summary=goal_summary,
            proof_state=proof_state,
            try_this=tuple(try_this),
            raw_output=combined[-4000:],
            error_reason=err_reason,
        )


def _extract_axioms_list(text: str) -> list[str] | None:
    """Extract `[ax1, ax2]` from Lean `#print axioms` message (`depends on axioms: [...]`)."""
    marker = "depends on axioms:"
    idx = (text or "").find(marker)
    if idx < 0:
        return None
    lb = text.find("[", idx + len(marker))
    if lb < 0:
        return None
    rb = text.find("]", lb + 1)
    if rb < 0:
        return None
    return [tok.strip() for tok in text[lb + 1 : rb].split(",") if tok.strip()]


def _extract_try_this(text: str) -> list[str]:
    out: list[str] = []
    src = text or ""
    marker = "Try this:"
    pos = 0
    while True:
        idx = src.find(marker, pos)
        if idx < 0:
            break
        after = src[idx + len(marker) :].lstrip(" \t")
        if after.startswith("\n"):
            after = after[1:].lstrip(" \t")
        nl = after.find("\n")
        cand = (after[:nl] if nl >= 0 else after).strip()
        if cand and cand not in out:
            out.append(cand)
        pos = idx + len(marker)
    return out


def _match_text_diag_header(line: str) -> tuple[int, int, str, str] | None:
    """Match `<file>:<line>:<col>: <error|warning|info>: <msg>` without regular expressions."""
    for sev in ("error", "warning", "info"):
        needle = f": {sev}:"
        idx = line.find(needle)
        if idx < 0:
            needle = f":{sev}:"
            idx = line.find(needle)
        if idx > 0:
            prefix = line[:idx]
            parts = prefix.rsplit(":", 2)
            if len(parts) == 3 and parts[1].strip().isdigit() and parts[2].strip().isdigit():
                msg = line[idx + len(needle) :].strip()
                return int(parts[1].strip()), int(parts[2].strip()), sev, msg
    return None


def _parse_lean_json_or_text(
    output: str,
    *,
    body_start_line: int,
    theorem_name: str,
    line_to_fitch_id: dict[int, str],
) -> tuple[tuple[KernelDiagnostic, ...], list[str], str, list[str]]:
    """Parse `lean --json` line-delimited JSON messages (with plain-text fallback)."""
    diags: list[KernelDiagnostic] = []
    axioms: list[str] = []
    goal_chunks: list[str] = []
    try_this: list[str] = []
    unparsed_lines: list[str] = []

    for raw_line in (output or "").splitlines():
        s = raw_line.strip()
        if not s:
            continue
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
                if isinstance(obj, dict) and "data" in obj and "severity" in obj:
                    sev = str(obj.get("severity") or "info")
                    data = str(obj.get("data") or "").strip()
                    pos = obj.get("pos") or {}
                    ln_num = int(pos.get("line", 0))
                    col_num = int(pos.get("column", 0))
                    body_line = max(0, ln_num - body_start_line + 1) if ln_num > 0 else 0

                    for tt in _extract_try_this(data):
                        if tt not in try_this:
                            try_this.append(tt)

                    if f"'{theorem_name}' does not depend on any axioms" in data:
                        continue
                    parsed_ax = _extract_axioms_list(data)
                    if parsed_ax is not None:
                        axioms.extend(parsed_ax)
                        continue

                    if "unsolved goals" in data:
                        goal_chunks.append(data)

                    diags.append(
                        KernelDiagnostic(
                            line=body_line,
                            col=col_num,
                            severity=sev,
                            message=data,
                            fitch_line_id=line_to_fitch_id.get(body_line),
                        )
                    )
                    continue
            except Exception:
                pass
        unparsed_lines.append(raw_line)

    if unparsed_lines:
        fallback_text = "\n".join(unparsed_lines)
        diags.extend(_parse_text_diagnostics(fallback_text, body_start_line, line_to_fitch_id))
        if not axioms:
            axioms.extend(_parse_axioms(fallback_text, theorem_name))
        if not goal_chunks:
            gs = _extract_goal_summary(fallback_text)
            if gs:
                goal_chunks.append(gs)
        for tt in _extract_try_this(fallback_text):
            if tt not in try_this:
                try_this.append(tt)

    return tuple(diags), axioms, "\n\n".join(goal_chunks)[:1600], try_this


def _parse_text_diagnostics(
    output: str,
    body_start_line: int,
    line_to_fitch_id: dict[int, str],
) -> tuple[KernelDiagnostic, ...]:
    lines = output.splitlines()
    out: list[KernelDiagnostic] = []
    i = 0
    while i < len(lines):
        hdr = _match_text_diag_header(lines[i])
        if hdr is None:
            i += 1
            continue
        raw_line, col, sev, first_msg = hdr
        msg_lines = [first_msg]
        i += 1
        while i < len(lines) and _match_text_diag_header(lines[i]) is None and "depends on axioms:" not in lines[i]:
            if lines[i].strip():
                msg_lines.append(lines[i])
            i += 1
        body_line = max(0, raw_line - body_start_line + 1)
        out.append(
            KernelDiagnostic(
                line=body_line,
                col=col,
                severity=sev,
                message="\n".join(msg_lines).strip(),
                fitch_line_id=line_to_fitch_id.get(body_line),
            )
        )
    return tuple(out)


def _parse_axioms(output: str, theorem_name: str) -> list[str]:
    if f"'{theorem_name}' does not depend on any axioms" in output:
        return []
    return _extract_axioms_list(output) or []


def _extract_goal_summary(output: str) -> str:
    idx = output.find("unsolved goals")
    if idx < 0:
        return ""
    return output[idx : idx + 1200].strip()
