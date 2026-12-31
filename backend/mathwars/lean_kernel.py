"""Zero-trust sandboxed Lean 4 / lean-beam verifier for MathWars.

Enforces:
- Locked theorem signature (user submission provides ONLY the proof body after `:= by`).
- Static pre-check rejecting `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
  `extern`, `native_decide`, and Lean metaprogramming escape hatches (`#eval`, `IO.`).
- Kernel verification via `lake env lean` (inside `bwrap` when available on Linux) or
  warm `lean-beam` toolchain, followed by `#print axioms` verification allowing ONLY
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

# Static guardrails before invoking Lean (defense-in-depth alongside sandbox + #print axioms)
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


@dataclass(frozen=True)
class KernelDiagnostic:
    """One structured Lean 4 diagnostic mapped back to both Lean line and Fitch line ID."""

    line: int  # 1-indexed line within the submitted tactic body (0 if theorem-level)
    col: int
    severity: str  # "error" | "warning" | "info"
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
    """Authoritative Lean 4 kernel outcome for a proof attempt."""

    verified: bool
    kernel_available: bool
    elapsed_ms: int
    axioms: tuple[str, ...] = ()
    constructive: bool = False
    diagnostics: tuple[KernelDiagnostic, ...] = ()
    goal_summary: str = ""
    raw_output: str = ""
    error_reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "verified": self.verified,
            "kernel_available": self.kernel_available,
            "elapsed_ms": self.elapsed_ms,
            "axioms": list(self.axioms),
            "constructive": self.constructive,
            "diagnostics": [d.to_dict() for d in self.diagnostics],
            "goal_summary": self.goal_summary,
            "error_reason": self.error_reason,
        }


def find_lean_binaries() -> tuple[str | None, str | None, str | None]:
    """Locate `(lake, lean, lean_beam)` binaries from PATH or `~/.elan/bin`."""
    extra = [str(Path.home() / ".elan" / "bin"), "/root/.elan/bin", "/usr/local/bin"]
    path_env = os.environ.get("PATH", "")
    search_path = os.pathsep.join([path_env, *extra])
    return (
        shutil.which("lake", path=search_path),
        shutil.which("lean", path=search_path),
        shutil.which("lean-beam", path=search_path),
    )


def static_check_proof_body(tactic_body: str, *, allow_sorry: bool = False) -> list[str]:
    """Fast static pre-check blocking escape hatches before invoking Lean."""
    # Strip line and block comments before scanning keywords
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
    body_lines = [
        ("  " + ln if ln.strip() and not ln.startswith("  ") else ln)
        for ln in (tactic_body or "").splitlines()
    ]
    footer_lines = [
        "",
        f"#print axioms {theorem_name}",
    ]
    source = "\n".join([*header_lines, *body_lines, *footer_lines]) + "\n"
    return source, body_start_line


class LeanKernelVerifier:
    """Runs sandboxed Lean 4 kernel checks against precompiled `lean_env`."""

    def __init__(
        self,
        *,
        lean_env_dir: Path,
        timeout_s: float = 25.0,
        use_bwrap: bool = True,
    ) -> None:
        self.lean_env_dir = Path(lean_env_dir).resolve()
        self.timeout_s = float(timeout_s)
        self.use_bwrap = bool(use_bwrap)

    def status(self) -> dict[str, Any]:
        lake, lean, beam = find_lean_binaries()
        has_olean = (self.lean_env_dir / ".lake" / "build" / "lib").exists()
        return {
            "available": bool(lake or lean),
            "lake": lake,
            "lean": lean,
            "lean_beam": beam,
            "bwrap": shutil.which("bwrap"),
            "lean_env_dir": str(self.lean_env_dir),
            "precompiled_oleans": has_olean,
        }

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
        """Verify `tactic_body` against locked `(theorem_name, theorem_signature)`."""
        t0 = time.monotonic()
        static_errs = static_check_proof_body(tactic_body, allow_sorry=allow_sorry)
        if static_errs:
            diags = tuple(
                KernelDiagnostic(line=1, col=1, severity="error", message=msg)
                for msg in static_errs
            )
            return VerificationResult(
                verified=False,
                kernel_available=bool(find_lean_binaries()[0] or find_lean_binaries()[1]),
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                diagnostics=diags,
                error_reason=static_errs[0],
            )

        lake_bin, lean_bin, _ = find_lean_binaries()
        if not lake_bin and not lean_bin:
            return VerificationResult(
                verified=False,
                kernel_available=False,
                elapsed_ms=int((time.monotonic() - t0) * 1000),
                diagnostics=(
                    KernelDiagnostic(
                        line=0,
                        col=0,
                        severity="error",
                        message="Lean 4 toolchain is not installed in this environment (run inside the MathWars container or install elan).",
                    ),
                ),
                error_reason="lean_not_installed",
            )

        source, body_start_line = assemble_verification_file(
            theorem_name=theorem_name,
            theorem_signature=theorem_signature,
            tactic_body=tactic_body,
            imports=imports,
        )

        with tempfile.TemporaryDirectory(prefix="mathwars_chk_") as tmp:
            chk_file = Path(tmp) / "Submission.lean"
            chk_file.write_text(source, encoding="utf-8")

            cmd = self._build_command(lake_bin, lean_bin, chk_file)
            env = dict(os.environ)
            extra_path = f"{Path.home() / '.elan' / 'bin'}:/root/.elan/bin"
            env["PATH"] = f"{extra_path}:{env.get('PATH', '')}"

            try:
                proc = subprocess.run(
                    cmd,
                    cwd=str(self.lean_env_dir),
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
                    error_reason="timeout",
                )

        elapsed_ms = int((time.monotonic() - t0) * 1000)
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        diags = _parse_diagnostics(combined, body_start_line, line_to_fitch_id or {})
        axioms = _parse_axioms(combined, theorem_name)

        bad_axioms = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
        has_error = proc.returncode != 0 or any(d.severity == "error" for d in diags)
        if not allow_sorry and any("sorry" in ax.lower() for ax in axioms):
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

        goal_summary = _extract_goal_summary(combined)
        verified = (not has_error) and (not allow_sorry)
        err_reason = ""
        if not verified:
            first_err = next((d.message for d in diags if d.severity == "error"), "")
            err_reason = first_err or ("proof incomplete (contains sorry)" if allow_sorry else "verification failed")

        return VerificationResult(
            verified=verified,
            kernel_available=True,
            elapsed_ms=elapsed_ms,
            axioms=tuple(axioms),
            constructive=verified and ("Classical.choice" not in axioms),
            diagnostics=diags,
            goal_summary=goal_summary,
            raw_output=combined[-4000:],
            error_reason=err_reason,
        )

    def _build_command(
        self,
        lake_bin: str | None,
        lean_bin: str | None,
        chk_file: Path,
    ) -> list[str]:
        base = [lake_bin, "env", "lean", str(chk_file)] if lake_bin else [lean_bin or "lean", str(chk_file)]
        bwrap = shutil.which("bwrap") if self.use_bwrap else None
        if bwrap and os.uname().sysname.lower() == "linux":
            return [
                bwrap,
                "--unshare-net",
                "--die-with-parent",
                "--ro-bind", "/", "/",
                "--bind", str(chk_file.parent), str(chk_file.parent),
                "--tmpfs", "/tmp",
                "--proc", "/proc",
                "--dev", "/dev",
                "--chdir", str(self.lean_env_dir),
                "--",
                *base,
            ]
        return base


def _parse_diagnostics(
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
    return output[idx : idx + 800].strip()
