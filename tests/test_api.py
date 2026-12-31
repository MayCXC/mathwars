"""End-to-end API, zero-trust Lean kernel guardrail, gallery unlock, and MCP tests."""

from __future__ import annotations

from pathlib import Path

from fastapi.testclient import TestClient
from mathwars.app import create_app
from mathwars.config import Settings
from mathwars.gemini_service import GeminiService
from mathwars.lean_kernel import (
    LeanKernelVerifier,
    VerificationResult,
    static_check_proof_body,
)
from mathwars.store import MathWarsStore


class _MockLeanVerifier(LeanKernelVerifier):
    """Deterministic test double that still runs real static guardrails (`sorry`, `axiom`, `native_decide`)."""

    def __init__(self) -> None:
        super().__init__(lean_env_dir=Path("."), timeout_s=5.0, use_bwrap=False)

    def status(self) -> dict:
        return {"available": True, "mode": "test-double"}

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
        errs = static_check_proof_body(tactic_body, allow_sorry=allow_sorry)
        if errs:
            return VerificationResult(
                verified=False,
                kernel_available=True,
                elapsed_ms=2,
                error_reason=errs[0],
            )
        if "FAIL_KERNEL" in tactic_body:
            return VerificationResult(
                verified=False,
                kernel_available=True,
                elapsed_ms=3,
                error_reason="type mismatch",
            )
        return VerificationResult(
            verified=not allow_sorry,
            kernel_available=True,
            elapsed_ms=4,
            axioms=("propext", "Quot.sound"),
            constructive=True,
        )


def _make_test_client(tmp_path: Path) -> TestClient:
    cfg = Settings(
        gemini_api_key="",
        model_interactive="gemini-helium",
        model_deep="gemini-4-neon",
        model_decision="gemini-decision-2",
        model_embedding="gemini-embedding-2",
        embedding_dim=64,
        lean_env_dir=tmp_path,
        lean_timeout_s=5.0,
        lean_use_bwrap=False,
        storage_backend="sqlite",
        sqlite_path=tmp_path / "test_mathwars.db",
        firestore_project="",
        firestore_collection_prefix="test_",
        session_secret="test-secret",
        max_requests_per_min=100,
        frontend_dist_dir=tmp_path / "no_dist",
    )
    store = MathWarsStore(backend="sqlite", sqlite_path=cfg.sqlite_path, embedding_dim=64)
    app = create_app(
        settings=cfg,
        store=store,
        verifier=_MockLeanVerifier(),
        gemini=GeminiService(cfg),
    )
    return TestClient(app)


def test_static_anti_cheat_guardrails() -> None:
    assert static_check_proof_body("sorry", allow_sorry=False)
    assert static_check_proof_body("native_decide", allow_sorry=False)
    assert static_check_proof_body("axiom cheat : False", allow_sorry=False)
    assert static_check_proof_body("IO.println \"hi\"", allow_sorry=False)
    assert static_check_proof_body("  -- comment with sorry ignored\n  omega", allow_sorry=False) == []


def test_codewars_solve_unlock_vote_and_canonical_grouping(tmp_path: Path) -> None:
    client = _make_test_client(tmp_path)

    # 1. Zero login wall: anonymous visitor immediately lists Katas and receives guest cookie
    r_list = client.get("/api/katas")
    assert r_list.status_code == 200
    katas = r_list.json()["katas"]
    assert len(katas) == 12
    kata_id = "fitch_hypothetical_syllogism"

    # 2. Solutions Gallery is LOCKED before solving (Codewars invariant)
    r_locked = client.get(f"/api/katas/{kata_id}/solutions")
    assert r_locked.status_code == 200
    assert r_locked.json()["unlocked"] is False

    # 3. Attempting to cheat with `sorry` fails verification
    r_bad = client.post("/api/proof/submit", json={"kata_id": kata_id, "lean_body": "  sorry"})
    assert r_bad.status_code == 200
    assert r_bad.json()["accepted"] is False

    # 4. Submitting a valid proof verifies & unlocks the gallery
    valid_lean = "  intro hp\n  have hq : Q := by exact hpq hp\n  exact hqr hq"
    r_sub = client.post(
        "/api/proof/submit",
        json={
            "kata_id": kata_id,
            "lean_body": valid_lean,
            "author_label": "Tester",
            "commentary": "Clean Fitch proof",
        },
    )
    assert r_sub.status_code == 200
    sub = r_sub.json()
    assert sub["accepted"] is True
    # Alpha-equivalent to the seeded Fitch solution -> grouped cleanly!
    assert sub["solver_count"] >= 2

    # 5. Solutions Gallery is now UNLOCKED and ranked by RACE+RM3+MMR
    r_gal = client.get(f"/api/katas/{kata_id}/solutions?axis=best_practice&mmr_lambda=0.7")
    assert r_gal.status_code == 200
    gal = r_gal.json()
    assert gal["unlocked"] is True
    assert len(gal["solutions"]) >= 2
    assert gal["ranking_engine"] == "RACE-LSH-KDE + RM3 + MMR"

    # 6. Dual-axis voting works after solve
    sol_id = gal["solutions"][0]["id"]
    r_vote = client.post(f"/api/solutions/{sol_id}/vote", json={"axis": "best_practice", "value": 1.0})
    assert r_vote.status_code == 200
    assert r_vote.json()["applied_damping_weight"] > 0.0

    # 7. Applied Algebra REPL endpoint works end-to-end
    r_alg = client.post("/api/algebra/eval", json={"expression": "2*a*x <= x^2 + a^2", "params": {"a": 1.5}})
    assert r_alg.status_code == 200
    assert len(r_alg.json()["plot"]["series"]) == 2
