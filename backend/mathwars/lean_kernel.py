"""Stateless Lean 4 (`LEAN_PATH` direct `.olean` + warm `lean-beam`) verifier & live row prober.

Enforces:
- Locked theorem signature (submissions and probes supply ONLY the proof body after `:= by`).
- Static pre-check rejecting `sorry` (on final solve), `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `native_decide`, and metaprogramming/IO directives (`#eval`, `IO.`).
- Direct toolchain `lean --json` invocation with `LEAN_PATH` pointing straight at precompiled
  `MathWarsLib` `.olean`s and a minimal secret-free child `env` (eliminating `lake env` startup
  and nested namespace conflicts inside Cloud Run's gVisor container sandbox).
- Warm `lean-beam` (`serve` / `sync` / `todo` / `goals` / `run-at` / `run-with`) broker queries for
  low-latency speculative row editing probes (`goals`, diagnostics, and `Try this:` suggestions).
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .mathjson import enrich_beam_proof_state, parse_lean_unsolved_goals_to_beam

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

_FORBIDDEN_PROOF_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("meta/IO", re.compile(r"(?:#eval|#reduce|\bIO\.|\brun_cmd\b|\bset_option\s+debug)")),
)

_DIAG_RE = re.compile(
    r"^(?P<file>[^:\n]+):(?P<line>\d+):(?P<col>\d+):\s*(?P<severity>error|warning|info):\s*(?P<msg>.*)$"
)
_AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
_TRY_THIS_RE = re.compile(r"Try this:\s*(?:\n\s*)?([^\n]+)")
_DECL_RE = re.compile(r"^(?:theorem|def|abbrev)\s+([A-Za-z0-9_'.]+)\s*(.+?)\s*:=", re.MULTILINE)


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
            "beam_handle": self.beam_handle,
            "error_reason": self.error_reason,
        }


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
    """Fast static pre-check blocking escape hatches before invoking Lean."""
    cleaned = re.sub(r"/-.*?-/", "", tactic_body or "", flags=re.DOTALL)
    cleaned = re.sub(r"--[^\n]*", "", cleaned)
    errors: list[str] = []
    if not cleaned.strip():
        return ["Proof body is empty."]
    if len(tactic_body) > 16_000:
        return ["Proof body exceeds 16,000 character limit."]
    for label, pat in _FORBIDDEN_PROOF_PATTERNS:
        if allow_sorry and label == "sorry":
            continue
        if pat.search(cleaned):
            errors.append(f"Forbidden construct in proof body: `{label}`.")
    return errors


def assemble_verification_file(
    *,
    theorem_name: str,
    theorem_signature: str,
    tactic_body: str,
    imports: tuple[str, ...] = ("MathWarsLib",),
) -> tuple[str, int]:
    """Assemble locked Lean 4 file and return `(source_text, body_start_line_1indexed)`."""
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


class LeanKernelVerifier:
    """Runs fast direct `LEAN_PATH` Lean 4 kernel checks and warm `lean-beam` speculative probes."""

    def __init__(
        self,
        *,
        lean_env_dir: Path,
        timeout_s: float = 15.0,
    ) -> None:
        self.lean_env_dir = Path(lean_env_dir).resolve()
        self.timeout_s = float(timeout_s)
        self._beam_daemon_proc: subprocess.Popen[str] | None = None
        self._beam_lock = threading.Lock()
        self._cached_symbols: list[dict[str, str]] | None = None

    def _clean_lean_env(self, home_dir: Path | None = None) -> dict[str, str]:
        """Build a minimal secret-free child process environment with `LEAN_PATH` set directly."""
        bin_dirs = _direct_toolchain_bin_dirs()
        env: dict[str, str] = {
            "PATH": os.pathsep.join([*bin_dirs, "/usr/bin", "/bin"]),
            "HOME": str(home_dir or self.lean_env_dir),
            "ELAN_HOME": os.environ.get("ELAN_HOME", "/opt/elan"),
            "LANG": "C.UTF-8",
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
        """Ensure a warm `lean-beam --root <lean_env_dir> serve` process is running."""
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
                for _ in range(12):
                    time.sleep(0.12)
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

    def warmup(self) -> None:
        """Pre-warm `lean-beam serve` and `BeamScratch.lean`'s `import MathWarsLib` snapshot on container start."""
        _, _, beam_bin = find_lean_binaries()
        if not beam_bin or not self.lean_env_dir.is_dir():
            return
        self._verify_via_warm_beam(
            beam_bin=beam_bin,
            theorem_name="_beam_warmup",
            theorem_signature=": True",
            tactic_body="  trivial",
            line_to_fitch_id={},
            allow_sorry=False,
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

    def list_workspace_symbols(self, query: str = "") -> list[dict[str, str]]:
        """Return matching `MathWarsLib` theorem/definition signatures for in-place row assistance."""
        if self._cached_symbols is None:
            syms: list[dict[str, str]] = []
            basic = self.lean_env_dir / "MathWarsLib" / "Basic.lean"
            if basic.is_file():
                src = basic.read_text(encoding="utf-8")
                for m in _DECL_RE.finditer(src):
                    nm = m.group(1).strip()
                    sig = " ".join(m.group(2).split())
                    full_nm = nm if nm.startswith("MathWars.") else f"MathWars.{nm}"
                    syms.append({"name": full_nm, "signature": sig})
            self._cached_symbols = syms
        q = (query or "").strip().lower()
        if not q:
            return self._cached_symbols[:8]
        return [s for s in self._cached_symbols if q in s["name"].lower() or q in s["signature"].lower()][:8]

    def beam_branch_probe(
        self,
        *,
        theorem_name: str,
        theorem_signature: str,
        prefix_tactic_body: str,
        candidate_tactic: str,
        parent_handle: dict[str, Any] | None = None,
    ) -> VerificationResult:
        """Probe one speculative tactic step via warm `lean-beam` (`run-at` / `run-with`),
        falling back cleanly to direct `LEAN_PATH` `verify(..., allow_sorry=True)` if unavailable.
        """
        _, _, beam_bin = find_lean_binaries()
        static_errs = static_check_proof_body(candidate_tactic, allow_sorry=False)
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
            probe_rel = f"BeamProbe_{uuid.uuid4().hex[:10]}.lean"
            probe_file = self.lean_env_dir / probe_rel
            try:
                if self._ensure_beam_daemon(beam_bin, env):
                    root_arg = str(self.lean_env_dir)
                    if parent_handle and isinstance(parent_handle, dict) and parent_handle.get("rel_path"):
                        rel = str(parent_handle["rel_path"])
                        proc = subprocess.run(
                            [beam_bin, "--root", root_arg, "run-with", rel, "-", "--", candidate_tactic],
                            cwd=root_arg,
                            env=env,
                            input=json.dumps(parent_handle["handle"]),
                            capture_output=True,
                            text=True,
                            timeout=min(8.0, self.timeout_s),
                            check=False,
                        )
                        if proc.returncode == 0 and proc.stdout.strip():
                            outer = json.loads(proc.stdout)
                            res = outer.get("result") if isinstance(outer.get("result"), dict) else outer
                            ok = bool(outer.get("ok", True)) and bool(res.get("success", True))
                            ps = enrich_beam_proof_state(res.get("proof_state"))
                            next_h = res.get("next_handle")
                            msgs = res.get("messages") or []
                            try_this = tuple(_extract_try_this("\n".join(str(m) for m in msgs)))
                            err_msg = "" if ok else (str(msgs[0]) if msgs else "tactic failed")
                            return VerificationResult(
                                verified=(ok and len(ps["goals"]) == 0),
                                kernel_available=True,
                                elapsed_ms=int((time.monotonic() - t0) * 1000),
                                proof_state=ps,
                                try_this=try_this,
                                beam_handle={"rel_path": rel, "handle": next_h} if next_h else None,
                                error_reason=err_msg,
                            )
                    else:
                        body = f"{prefix_tactic_body.rstrip()}\n  sorry" if prefix_tactic_body.strip() else "  sorry"
                        source, body_start = assemble_verification_file(
                            theorem_name=theorem_name,
                            theorem_signature=theorem_signature,
                            tactic_body=body,
                        )
                        probe_file.write_text(source, encoding="utf-8")
                        sync_p = subprocess.run(
                            [beam_bin, "--root", root_arg, "sync", probe_rel],
                            cwd=root_arg,
                            env=env,
                            capture_output=True,
                            text=True,
                            timeout=min(8.0, self.timeout_s),
                            check=False,
                        )
                        if sync_p.returncode == 0 and sync_p.stdout.strip():
                            sync_outer = json.loads(sync_p.stdout)
                            doc_ver = str((sync_outer.get("result") or {}).get("version", 1))
                            sorry_line_0 = body_start + len(body.splitlines()) - 2
                            run_p = subprocess.run(
                                [
                                    beam_bin,
                                    "--root",
                                    root_arg,
                                    "run-at",
                                    probe_rel,
                                    doc_ver,
                                    str(sorry_line_0),
                                    "2",
                                    "--",
                                    candidate_tactic,
                                ],
                                cwd=root_arg,
                                env=env,
                                capture_output=True,
                                text=True,
                                timeout=min(8.0, self.timeout_s),
                                check=False,
                            )
                            if run_p.returncode == 0 and run_p.stdout.strip():
                                outer = json.loads(run_p.stdout)
                                res = outer.get("result") if isinstance(outer.get("result"), dict) else outer
                                ok = bool(outer.get("ok", True)) and bool(res.get("success", True))
                                ps = enrich_beam_proof_state(res.get("proof_state"))
                                msgs = res.get("messages") or []
                                try_this = tuple(_extract_try_this("\n".join(str(m) for m in msgs)))
                                err_msg = "" if ok else (str(msgs[0]) if msgs else "tactic failed")
                                return VerificationResult(
                                    verified=(ok and len(ps["goals"]) == 0),
                                    kernel_available=True,
                                    elapsed_ms=int((time.monotonic() - t0) * 1000),
                                    proof_state=ps,
                                    try_this=try_this,
                                    error_reason=err_msg,
                                )
            except Exception:
                pass
            finally:
                try:
                    if probe_file.exists():
                        subprocess.run(
                            [beam_bin, "--root", str(self.lean_env_dir), "close", probe_rel],
                            cwd=str(self.lean_env_dir),
                            env=env,
                            capture_output=True,
                            timeout=1.5,
                            check=False,
                        )
                        probe_file.unlink(missing_ok=True)
                except Exception:
                    probe_file.unlink(missing_ok=True)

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

    def _verify_via_warm_beam(
        self,
        *,
        beam_bin: str,
        theorem_name: str,
        theorem_signature: str,
        tactic_body: str,
        line_to_fitch_id: dict[int, str],
        allow_sorry: bool,
        imports: tuple[str, ...] = ("MathWarsLib",),
        focus_body_line: int | None = None,
    ) -> VerificationResult | None:
        """Stateless warm `lean-beam sync BeamScratch.lean --diagnostics all` check.

        Keeping a single persistent `BeamScratch.lean` inside `lean_env_dir` preserves Lean LSP's
        elaborated `import MathWarsLib` header snapshot across calls without retaining cross-request
        proof session state.
        """
        if not self.lean_env_dir.is_dir():
            return None
        t0 = time.monotonic()
        env = self._clean_lean_env()
        scratch_rel = "BeamScratch.lean"
        scratch_file = self.lean_env_dir / scratch_rel
        root_arg = str(self.lean_env_dir)

        with self._beam_lock:
            if not self._ensure_beam_daemon(beam_bin, env):
                return None
            source, body_start_line = assemble_verification_file(
                theorem_name=theorem_name,
                theorem_signature=theorem_signature,
                tactic_body=tactic_body,
                imports=imports,
            )
            try:
                scratch_file.write_text(source, encoding="utf-8")
                sync_p = subprocess.run(
                    [beam_bin, "--root", root_arg, "sync", scratch_rel, "--diagnostics", "all"],
                    cwd=root_arg,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=min(12.0, self.timeout_s),
                    check=False,
                )
                if sync_p.returncode != 0 or not sync_p.stdout.strip():
                    return None
                sync_outer = json.loads(sync_p.stdout)
                if not sync_outer.get("ok", True):
                    return None
                res = sync_outer.get("result") if isinstance(sync_outer.get("result"), dict) else sync_outer
                doc_ver = str(res.get("version", 1))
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
                    m_ax = _AXIOMS_RE.search(msg)
                    if m_ax:
                        axioms.extend([tok.strip() for tok in m_ax.group(1).split(",") if tok.strip()])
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

                for bmsg in readiness.get("blockingMessages") or readiness.get("blocking_messages") or []:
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

                if focus_body_line is not None and not proof_state.get("goals"):
                    lsp_line_0 = max(0, body_start_line + focus_body_line - 2)
                    goals_p = subprocess.run(
                        [beam_bin, "--root", root_arg, "goals", "before", scratch_rel, doc_ver, str(lsp_line_0), "2"],
                        cwd=root_arg,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=3.0,
                        check=False,
                    )
                    if goals_p.returncode == 0 and goals_p.stdout.strip():
                        g_outer = json.loads(goals_p.stdout)
                        g_res = g_outer.get("result") if isinstance(g_outer.get("result"), dict) else g_outer
                        ps_focus = enrich_beam_proof_state(g_res.get("proof_state") or g_res)
                        if ps_focus.get("goals"):
                            proof_state = ps_focus

                cleaned_body = re.sub(r"/-.*?-/", "", tactic_body or "", flags=re.DOTALL)
                cleaned_body = re.sub(r"--[^\n]*", "", cleaned_body)
                uses_sorry = any("sorry" in ax.lower() for ax in axioms) or bool(re.search(r"\bsorry\b", cleaned_body))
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

    def probe_draft_sheet(
        self,
        *,
        theorem_name: str,
        theorem_signature: str,
        tactic_body: str,
        line_to_fitch_id: dict[int, str],
        focus_body_line: int | None = None,
    ) -> VerificationResult:
        """Stateless live row-edit probe: runs warm `lean-beam sync` + `goals before` when active,
        falling back seamlessly to direct `LEAN_PATH` `lean --json`.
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

        if beam_bin:
            warm = self._verify_via_warm_beam(
                beam_bin=beam_bin,
                theorem_name=theorem_name,
                theorem_signature=theorem_signature,
                tactic_body=tactic_body,
                line_to_fitch_id=line_to_fitch_id,
                allow_sorry=True,
                focus_body_line=focus_body_line,
            )
            if warm is not None:
                return warm

        return self.verify(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
            tactic_body=tactic_body,
            line_to_fitch_id=line_to_fitch_id,
            allow_sorry=True,
        )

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
        """Verify `tactic_body` against locked `(theorem_name, theorem_signature)` via direct `lean --json`."""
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
            warm = self._verify_via_warm_beam(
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

        cleaned_body = re.sub(r"/-.*?-/", "", tactic_body or "", flags=re.DOTALL)
        cleaned_body = re.sub(r"--[^\n]*", "", cleaned_body)
        uses_sorry = any("sorry" in ax.lower() for ax in axioms) or bool(re.search(r"\bsorry\b", cleaned_body))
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


def _extract_try_this(text: str) -> list[str]:
    out: list[str] = []
    for m in _TRY_THIS_RE.finditer(text or ""):
        cand = m.group(1).strip()
        if cand and cand not in out:
            out.append(cand)
    return out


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
                    m_ax = _AXIOMS_RE.search(data)
                    if m_ax:
                        axioms.extend([tok.strip() for tok in m_ax.group(1).split(",") if tok.strip()])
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
        m = _DIAG_RE.match(lines[i])
        if not m:
            i += 1
            continue
        raw_line = int(m.group("line"))
        col = int(m.group("col"))
        sev = m.group("severity")
        msg_lines = [m.group("msg").strip()]
        i += 1
        while i < len(lines) and not _DIAG_RE.match(lines[i]) and "depends on axioms:" not in lines[i]:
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
    m = _AXIOMS_RE.search(output)
    if not m:
        return []
    return [tok.strip() for tok in m.group(1).split(",") if tok.strip()]


def _extract_goal_summary(output: str) -> str:
    idx = output.find("unsolved goals")
    if idx < 0:
        return ""
    return output[idx : idx + 1200].strip()
