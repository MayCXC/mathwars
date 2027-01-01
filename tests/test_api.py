"""End-to-end API, Proof-DAG CRDT, stateless row probe, zero-trust Lean kernel guardrail, Clear/Clever Solutions, and MCP tests."""

from __future__ import annotations

from pathlib import Path

from fastapi.testclient import TestClient
from mathwars.app import create_app
from mathwars.config import Settings
from mathwars.gemini_service import GeminiService
from mathwars.lean_kernel import (
    KernelDiagnostic,
    LeanKernelVerifier,
    VerificationResult,
    static_check_proof_body,
)
from mathwars.store import MathWarsStore


class _MockLeanVerifier(LeanKernelVerifier):
    """Deterministic test double that still runs real static guardrails (`sorry`, `axiom`, `native_decide`)."""

    def __init__(self, lean_env_dir: Path | None = None) -> None:
        super().__init__(lean_env_dir=lean_env_dir or Path("."), timeout_s=5.0)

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
                proof_state={"goals": []},
                error_reason=errs[0],
            )
        if "FAIL_KERNEL" in tactic_body:
            first_cid = next(iter((line_to_fitch_id or {}).values()), None)
            return VerificationResult(
                verified=False,
                kernel_available=True,
                elapsed_ms=3,
                diagnostics=(
                    KernelDiagnostic(
                        line=1,
                        col=2,
                        severity="error",
                        message="type mismatch",
                        fitch_line_id=first_cid,
                    ),
                ),
                proof_state={"goals": []},
                error_reason="type mismatch",
            )
        try_this = ("exact MathWars.int_am_gm a b",) if "exact?" in tactic_body else ()
        return VerificationResult(
            verified=("sorry" not in tactic_body),
            kernel_available=True,
            elapsed_ms=4,
            axioms=("propext", "Quot.sound"),
            constructive=True,
            proof_state={"goals": []},
            try_this=try_this,
        )


def _make_test_client(tmp_path: Path) -> TestClient:
    real_lean_env = Path(__file__).resolve().parents[1] / "lean_env"
    cfg = Settings(
        embedding_dim=64,
        lean_env=real_lean_env,
        lean_timeout_s=5.0,
        storage="sqlite",
        sqlite_path=tmp_path / "test_mathwars.db",
        firestore_prefix="test_",
        session_secret="test-secret",
        rate_limit_rpm=100,
        frontend_dist=tmp_path / "no_dist",
    )
    store = MathWarsStore(backend="sqlite", sqlite_path=cfg.sqlite_path, embedding_dim=64)
    app = create_app(
        settings=cfg,
        store=store,
        verifier=_MockLeanVerifier(lean_env_dir=real_lean_env),
        gemini=GeminiService(cfg, enabled=False),
    )
    return TestClient(app)


def test_static_anti_cheat_guardrails() -> None:
    assert static_check_proof_body("sorry", allow_sorry=False)
    assert static_check_proof_body("native_decide", allow_sorry=False)
    assert static_check_proof_body("axiom cheat : False", allow_sorry=False)
    assert static_check_proof_body('IO.println "hi"', allow_sorry=False)
    assert static_check_proof_body("  -- comment with sorry ignored\n  omega", allow_sorry=False) == []


def test_sequent_dag_solve_unlock_clear_clever_vote_and_grouping(tmp_path: Path) -> None:
    client = _make_test_client(tmp_path)

    # 1. Zero login wall: anonymous visitor immediately lists Sequents across 4 Theories
    r_list = client.get("/api/sequents")
    assert r_list.status_code == 200
    sequents = r_list.json()["sequents"]
    assert len(sequents) == 12
    seq_id = "fitch_hypothetical_syllogism"

    # 2. Fetch Sequent detail + content-addressed root Proof-DAG state
    r_seq = client.get(f"/api/sequents/{seq_id}")
    assert r_seq.status_code == 200
    seq = r_seq.json()
    assert isinstance(seq["signature_math_json"], list)
    root_state_id = seq["root_state_id"]

    # 3. Stateless `/api/proof/probe` checks in-place draft & symbols without mutating Proof-DAG
    r_amgm = client.get("/api/sequents/alg_am_gm_int").json()
    draft_sheet = r_amgm["starter_sheet"]
    draft_sheet["cells"].insert(
        -1,
        {
            "id": "probe_draft",
            "depth": 0,
            "role": "claim",
            "label": "h_try",
            "formula": "2 * a * b ≤ a * a + b * b",
            "rule": "Have",
            "tactic": "exact?",
        },
    )
    r_probe = client.post(
        "/api/proof/probe",
        json={
            "sequent_id": "alg_am_gm_int",
            "sheet": draft_sheet,
            "focus_cell_id": "probe_draft",
            "symbol_query": "int_sq",
        },
    )
    assert r_probe.status_code == 200
    probe_json = r_probe.json()
    assert probe_json["verification"]["try_this"] == ["exact MathWars.int_am_gm a b"]
    assert any("int_sq" in s["name"] for s in probe_json["symbols"])
    # Confirm Proof-DAG was NOT mutated by speculative probing
    assert len(client.get("/api/sequents/alg_am_gm_int/dag").json()["nodes"]) == 1

    # 4. Step Proof-DAG via homoiconic Level-2 S-expression op
    r_step = client.post(
        "/api/dag/step",
        json={
            "sequent_id": seq_id,
            "parent_state_id": root_state_id,
            "op": '(@add claim "P -> P" Have "intro hp; exact hp")',
            "verify_kernel": True,
        },
    )
    assert r_step.status_code == 200
    child_node = r_step.json()["node"]
    assert child_node["parent_id"] == root_state_id
    assert len(r_step.json()["nodes"]) >= 2

    # 5. Solutions view is LOCKED before solving
    r_locked = client.get(f"/api/sequents/{seq_id}/solutions")
    assert r_locked.status_code == 200
    assert r_locked.json()["unlocked"] is False

    # 6. Attempting to cheat with `sorry` fails verification
    r_bad = client.post("/api/proof/submit", json={"sequent_id": seq_id, "lean_body": "  sorry"})
    assert r_bad.status_code == 200
    assert r_bad.json()["accepted"] is False

    # 7. Submitting a valid proof verifies & unlocks Solutions
    valid_lean = "  intro hp\n  have hq : Q := by exact hpq hp\n  exact hqr hq"
    r_sub = client.post(
        "/api/proof/submit",
        json={
            "sequent_id": seq_id,
            "lean_body": valid_lean,
            "author_label": "Tester",
            "commentary": "Clean Fitch subordinate proof",
        },
    )
    assert r_sub.status_code == 200
    sub = r_sub.json()
    assert sub["accepted"] is True
    assert sub["solver_count"] >= 2
    assert sub["sheet"]["lattice_summary"]["proved"] >= 1

    # 8. Solutions are now UNLOCKED and ranked by RACE+RM3+MMR on Clear / Clever axes
    r_gal = client.get(f"/api/sequents/{seq_id}/solutions?axis=clear&mmr_lambda=0.7")
    assert r_gal.status_code == 200
    gal = r_gal.json()
    assert gal["unlocked"] is True
    assert len(gal["solutions"]) >= 2
    assert gal["ranking_engine"] == "RACE-LSH-KDE + RM3 + MMR"

    # 9. Clear & Clever voting works after solve
    sol_id = gal["solutions"][0]["id"]
    r_vote = client.post(f"/api/solutions/{sol_id}/vote", json={"axis": "clear", "value": 1.0})
    assert r_vote.status_code == 200
    assert r_vote.json()["applied_damping_weight"] > 0.0

    # 10. Symbolic algebra MathJSON endpoint works end-to-end
    r_alg = client.post("/api/algebra/eval", json={"expression": "2*a*x <= x^2 + a^2", "params": {"a": 1.5}})
    assert r_alg.status_code == 200
    alg_json = r_alg.json()
    assert len(alg_json["plot"]["series"]) == 2
    assert isinstance(alg_json["plot"]["series"][0]["math_json"], list)
    assert isinstance(alg_json["pods"][0]["math_json"], list)

    # 11. Closing the open `?` goal hole via `/api/dag/step` (`@sheet`) automatically verifies & unlocks Solutions
    r_seq2 = client.get("/api/sequents/fitch_contrapositive")
    assert r_seq2.status_code == 200
    seq2 = r_seq2.json()
    r_auto = client.post(
        "/api/dag/step",
        json={
            "sequent_id": "fitch_contrapositive",
            "parent_state_id": seq2["root_state_id"],
            "op": [
                "@sheet",
                [
                    {
                        "id": "a1",
                        "depth": 1,
                        "role": "hypothesis",
                        "label": "hnq",
                        "formula": "¬Q",
                        "rule": "Hypothesis",
                    },
                    {"id": "a2", "depth": 2, "role": "hypothesis", "label": "hp", "formula": "P", "rule": "Hypothesis"},
                    {
                        "id": "c1",
                        "depth": 2,
                        "role": "claim",
                        "label": "hq",
                        "formula": "Q",
                        "rule": "→E",
                        "refs": ["hpq", "hp"],
                    },
                    {"id": "g1", "depth": 2, "role": "goal", "formula": "False", "rule": "¬E", "refs": ["hnq", "hq"]},
                ],
            ],
        },
    )
    assert r_auto.status_code == 200
    assert r_auto.json()["auto_solved"] is True
    r_gal2 = client.get("/api/sequents/fitch_contrapositive/solutions")
    assert r_gal2.json()["unlocked"] is True


def test_builtin_mcp_catalog_prompts_memory_and_tool_agent(tmp_path: Path) -> None:
    client = _make_test_client(tmp_path)

    r_cat = client.get("/api/mcp/catalog")
    assert r_cat.status_code == 200
    cat = r_cat.json()
    assert len(cat["tools"]) >= 10
    assert len(cat["prompts"]) == 4
    assert len(cat["resources"]) == 4

    r_pr = client.get("/api/mcp/prompts/fitch_guided_derivation?sequent_id=alg_am_gm_int")
    assert r_pr.status_code == 200
    assert "sequent_am_gm" in r_pr.json()["rendered"]

    r_mem = client.post(
        "/api/memory",
        json={
            "title": "Square non-negativity",
            "content": "Complete the square via MathWars.int_sq_nonneg (a - b)",
            "formula": "0 <= (a - b)^2",
            "sequent_id": "alg_am_gm_int",
        },
    )
    assert r_mem.status_code == 200
    saved_mem = r_mem.json()["memory"]
    assert saved_mem["math_json"][0] == "LessEqual"

    r_mem_list = client.get("/api/memory?query=square")
    assert r_mem_list.status_code == 200
    assert len(r_mem_list.json()["memories"]) == 1

    r_seq = client.get("/api/sequents/alg_am_gm_int")
    root_sid = r_seq.json()["root_state_id"]
    r_chat = client.post(
        "/api/agent/chat",
        json={
            "sequent_id": "alg_am_gm_int",
            "state_id": root_sid,
            "message": '(@add claim "0 <= (a - b) * (a - b)" Have "exact MathWars.int_sq_nonneg (a - b)")',
        },
    )
    assert r_chat.status_code == 200
    chat_res = r_chat.json()
    assert chat_res["active_state_id"] != root_sid
    assert chat_res["tool_traces"][0]["tool"] == "step_proof_dag"
    assert len(chat_res["nodes"]) >= 2

    r_del = client.delete(f"/api/memory/{saved_mem['id']}")
    assert r_del.status_code == 200
    assert r_del.json()["deleted"] is True


def test_pydantic_settings_and_native_genai_env_precedence(monkeypatch) -> None:
    monkeypatch.setenv("MATHWARS_STORAGE", "firestore")
    monkeypatch.setenv("MATHWARS_RATE_LIMIT_RPM", "150")
    cfg = Settings()
    assert cfg.storage == "firestore"
    assert cfg.rate_limit_rpm == 150
    assert not hasattr(cfg, "use_bwrap")
    assert not hasattr(cfg, "gemini_api_key")
    assert not hasattr(cfg, "firestore_project")

    monkeypatch.delenv("GOOGLE_API_KEY", raising=False)
    monkeypatch.delenv("GEMINI_API_KEY", raising=False)
    monkeypatch.delenv("GOOGLE_GENAI_USE_VERTEXAI", raising=False)
    assert GeminiService(cfg).configured is False

    monkeypatch.setenv("GEMINI_API_KEY", "test-gemini-key")
    svc_gemini = GeminiService(cfg)
    assert svc_gemini.configured is True
    assert svc_gemini._get_client()._api_client.api_key == "test-gemini-key"

    monkeypatch.setenv("GOOGLE_API_KEY", "test-google-key")
    svc_both = GeminiService(cfg)
    assert svc_both._get_client()._api_client.api_key == "test-google-key"


def test_unified_sequent_persistence_aggregates_and_fitch_scope_compilation(tmp_path: Path) -> None:
    from mathwars.mathjson import expr_to_mathjson, mathjson_to_lean
    from mathwars.sheet import Sheet, sheet_to_lean

    # 1. All Sequents (initial seeds & runtime custom) persist uniformly in `sequents` and aggregate `(solve_count, solution_count)`
    client = _make_test_client(tmp_path)
    r_before = client.get("/api/sequents/fitch_hypothetical_syllogism").json()
    assert r_before["solution_count"] >= 2
    assert r_before["solve_count"] >= 2

    # Submitting a new distinct solution increments both `solution_count` and `solve_count` on the Sequent entity
    r_sub = client.post(
        "/api/proof/submit",
        json={
            "sequent_id": "fitch_hypothetical_syllogism",
            "lean_body": "  intro p\n  apply hqr\n  exact hpq p",
            "author_label": "AggregatorTest",
        },
    )
    assert r_sub.status_code == 200 and r_sub.json()["accepted"] is True
    r_after = client.get("/api/sequents/fitch_hypothetical_syllogism").json()
    assert r_after["solve_count"] == r_before["solve_count"] + 1
    assert r_after["solution_count"] == r_before["solution_count"] + 1

    # 2. Balanced Lean binder parsing preserves nested-paren premises `(h : P ∧ (Q ∨ R))`
    r_dist = client.get("/api/sequents/fitch_and_dist_or").json()
    dist_hyps = [c for c in r_dist["starter_sheet"]["cells"] if c["role"] == "hypothesis"]
    assert len(dist_hyps) == 1 and dist_hyps[0]["label"] == "h" and "∨" in dist_hyps[0]["formula"]

    # Normative MathJSON -> Lean 4 projection handles squares `(a - b)^2` and right-associative `Implies`
    assert mathjson_to_lean(expr_to_mathjson("0 <= (a - b)^2")) == "0 ≤ (a - b) * (a - b)"
    assert mathjson_to_lean(expr_to_mathjson("(P -> Q) -> R")) == "(P → Q) → R"
    assert mathjson_to_lean(expr_to_mathjson("a - (b - c)")) == "a - (b - c)"

    # 3. Closed intermediate subproofs, sibling `∨E` case bars, and `IndBase`/`IndStep` bars compile cleanly to Lean 4
    s_or = Sheet.from_dict(
        {
            "theorem_name": "sequent_and_dist_or",
            "theorem_signature": "{P Q R : Prop} (h : P ∧ (Q ∨ R)) : (P ∧ Q) ∨ (P ∧ R)",
            "goal_formula": "(P ∧ Q) ∨ (P ∧ R)",
            "cells": [
                {
                    "id": "c1",
                    "depth": 0,
                    "role": "claim",
                    "label": "hp",
                    "formula": "P",
                    "rule": "∧E1",
                    "refs": ["h"],
                    "tactic": "exact h.1",
                },
                {
                    "id": "c2",
                    "depth": 0,
                    "role": "claim",
                    "label": "hqr",
                    "formula": "Q ∨ R",
                    "rule": "∧E2",
                    "refs": ["h"],
                    "tactic": "exact h.2",
                },
                {
                    "id": "h_cl",
                    "depth": 1,
                    "role": "hypothesis",
                    "label": "hq",
                    "formula": "Q",
                    "rule": "CaseLeft",
                    "refs": ["hqr"],
                },
                {
                    "id": "g_cl",
                    "depth": 1,
                    "role": "goal",
                    "formula": "(P ∧ Q) ∨ (P ∧ R)",
                    "rule": "∨I1",
                    "tactic": "exact Or.inl ⟨hp, hq⟩",
                },
                {
                    "id": "h_cr",
                    "depth": 1,
                    "role": "hypothesis",
                    "label": "hr",
                    "formula": "R",
                    "rule": "CaseRight",
                    "refs": ["hqr"],
                },
                {
                    "id": "g_cr",
                    "depth": 1,
                    "role": "goal",
                    "formula": "(P ∧ Q) ∨ (P ∧ R)",
                    "rule": "∨I2",
                    "tactic": "exact Or.inr ⟨hp, hr⟩",
                },
            ],
        }
    )
    # Verify sibling-bar isolation: `hr` branch cannot illegally cite `hq` from sibling branch!
    s_leak = Sheet.from_dict(
        {
            **s_or.to_dict(),
            "cells": [
                *s_or.to_dict()["cells"][:5],
                {
                    "id": "g_leak",
                    "depth": 1,
                    "role": "goal",
                    "formula": "(P ∧ Q) ∨ (P ∧ R)",
                    "rule": "Reit",
                    "refs": ["hq"],
                },
            ],
        }
    )
    assert "Discharged subordinate proof" in s_leak.cells[-1].scope_error
    comp_or = sheet_to_lean(s_or)
    assert "rcases hqr with hq | hr" in comp_or.tactic_body

    # Closed intermediate subordinate bar `[| ha : A ... | hb : B]` compiles to `have sub_s_ha : (A) → (B) := by`
    s_closed_sub = Sheet.from_dict(
        {
            "theorem_name": "t_sub",
            "theorem_signature": "{P Q : Prop} (hpq : P → Q) (hp : P) : Q",
            "goal_formula": "Q",
            "cells": [
                {"id": "ha", "depth": 1, "role": "hypothesis", "label": "x", "formula": "P", "rule": "Hypothesis"},
                {
                    "id": "hb",
                    "depth": 1,
                    "role": "claim",
                    "label": "y",
                    "formula": "Q",
                    "rule": "→E",
                    "refs": ["hpq", "x"],
                },
                {"id": "g", "depth": 0, "role": "goal", "formula": "Q", "rule": "→E", "tactic": "exact sub_s_ha hp"},
            ],
        }
    )
    comp_sub = sheet_to_lean(s_closed_sub)
    assert "have sub_s_ha : (P) → (Q) := by" in comp_sub.tactic_body
    assert "exact sub_s_ha hp" in comp_sub.tactic_body


def test_zero_regex_ueyama_compiler_invariants() -> None:
    """Enforce zero regexes across backend & frontend and test recursive-descent/lexer edge cases."""
    import ast as py_ast
    from pathlib import Path

    from mathwars.cas import evaluate_algebra_repl
    from mathwars.lean_kernel import static_check_proof_body
    from mathwars.mathjson import expr_to_mathjson, mathjson_to_latex, signature_to_latex
    from mathwars.sheet import parse_homoiconic_fitch

    repo_root = Path(__file__).resolve().parents[1]

    # 1. Zero `import re` across `backend/mathwars/*.py`
    for py_file in (repo_root / "backend" / "mathwars").glob("*.py"):
        tree = py_ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Import):
                assert all(alias.name != "re" for alias in node.names), f"`import re` forbidden in {py_file}"
            elif isinstance(node, py_ast.ImportFrom):
                assert node.module != "re", f"`from re import ...` forbidden in {py_file}"

    # 2. Zero regex methods/constructors across `frontend/src/*.ts{,x}`
    forbidden_ts = ("RegExp(", ".match(", ".matchAll(", ".test(")
    for ts_file in [
        *(repo_root / "frontend" / "src").glob("*.ts"),
        *(repo_root / "frontend" / "src").glob("*.tsx"),
    ]:
        src = ts_file.read_text(encoding="utf-8")
        for pat in forbidden_ts:
            assert pat not in src, f"Regex call {pat!r} forbidden in {ts_file}"

    # 3. Arbitrary-depth (>4 levels) recursive-descent LaTeX `\frac` & `\sqrt` parsing
    deep_tex = r"\frac{\frac{1 + \frac{a}{\frac{b}{c + \frac{d}{e}}}}{x}}{\sqrt{y + \sqrt{z}}}"
    deep_ast = expr_to_mathjson(deep_tex)
    assert isinstance(deep_ast, list) and deep_ast[0] == "Divide"
    assert r"\frac" in mathjson_to_latex(deep_ast) and r"\sqrt" in mathjson_to_latex(deep_ast)

    # 4. Nested Lean 4 `/- ... -/` block comments & string literals handled cleanly by `tokenize_lean`
    nested_comment_proof = (
        '  /- outer /- sorry admit unsafe -/ still inside comment -/\n  have _s : String := "sorry"\n  exact hp'
    )
    assert static_check_proof_body(nested_comment_proof, allow_sorry=False) == []
    assert any("sorry" in e for e in static_check_proof_body("  /- closed -/\n  sorry", allow_sorry=False))

    # 5. AST-projected `signature_latex` handles nested-parenthesis premises without string mangling
    sig_tex = signature_to_latex("{P Q R : Prop} (h : P ∧ (Q ∨ R)) : (P ∧ Q) ∨ (P ∧ R)")
    assert r"\vdash" in sig_tex and r"\land" in sig_tex and r"\lor" in sig_tex

    # 6. Unified `expr_to_mathjson -> mathjson_to_sympy` CAS (zero `eval` / `sympy_parser`)
    cas_res = evaluate_algebra_repl("(a - b)(a + b) = a^2 - b^2")
    assert cas_res["lattice"] == "proved" and cas_res["counterexample"] is None

    # 7. Balanced trailing `[Rule]` citation scanner preserves `[...]` inside formulas
    parsed_sheet = parse_homoiconic_fitch(
        "1 | h1 : f(a) = b [Hypothesis]\n2 | h2 : f(a) = b [Reit h1]",
        theorem_name="t_row",
        theorem_signature="(a b : Int) : True",
    )
    assert len(parsed_sheet.cells) == 2 and parsed_sheet.cells[1].rule == "Reit"

    # 8. Hole-calculus invariants: `@intro` unfolds nested Fitch bars (`depth 1 -> depth 2`),
    #    `@add` fills matching open goal holes in-place without 3x duplication, and `_node_is_cleanly_verified`
    #    never treats a sheet containing `empty_hole` / `error_hole` as verified.
    from mathwars.mcts import _node_is_cleanly_verified
    from mathwars.sheet import lean_to_sheet, reduce_sheet

    s_contra = lean_to_sheet("", theorem_name="t_c", theorem_signature="{P Q : Prop} (hpq : P → Q) : ¬Q → ¬P")
    s_c1 = reduce_sheet(s_contra, ["@intro", "goal", "hnq"])
    s_c2 = reduce_sheet(s_c1, ["@intro", "goal", "hp"])
    assert [c.depth for c in s_c2.cells if c.role != "domain"] == [0, 1, 2, 2]
    assert s_c2.cells[-1].formula == "False" and s_c2.cells[-1].hole_kind == "empty_hole"

    s_diff = lean_to_sheet("", theorem_name="t_d", theorem_signature="(a b : Int) : a * a - b * b = (a - b) * (a + b)")
    s_diff_1 = reduce_sheet(
        s_diff,
        ["@add", "claim", "a * a - b * b = (a - b) * (a + b)", "Have", "first | omega | grind"],
    )
    non_dom = [c for c in s_diff_1.cells if c.role != "domain"]
    assert len(non_dom) == 1 and non_dom[0].role == "goal" and non_dom[0].hole_kind == "filled"

    assert not _node_is_cleanly_verified(
        {
            "verification": {"verified": True},
            "sheet": {"cells": [{"id": "goal", "role": "goal", "hole_kind": "empty_hole"}]},
        }
    )
