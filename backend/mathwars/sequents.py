"""Curated MathWars Sequents across 4 Theories (Fitch Logic, Applied Algebra, Number Theory, Prove or Disprove).

Every Sequent carries a locked Lean 4 theorem signature (SHA-256) verified against pure
Lean 4 v4.37 Core + `MathWarsLib`, paired with a starter homoiconic Fitch `Sheet` (with
normative `MathJSON` expressions, Explanaria `Domain` bounds, and Belnap A4 4VL states),
an optional Explanaria expression, and reference Solutions spanning distinct styles.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from typing import Any

from .fitch import FitchScope, lean_to_fitch
from .mathjson import expr_to_mathjson
from .sheet import Sheet, lean_to_sheet


@dataclass(frozen=True)
class SeedSolution:
    """Initial reference solution demonstrating post-solve RACE+RM3+MMR Clear vs Clever ranking."""

    author_label: str
    style_cluster: str  # internal seed label only; never displayed in the opaque UI
    lean_body: str
    commentary: str
    initial_clear_votes: int = 0
    initial_clever_votes: int = 0


@dataclass(frozen=True)
class SequentSpec:
    """One locked MathWars Sequent."""

    id: str
    theory: str
    tier: int  # 1 (entry) .. 5 (deep)
    title: str
    polarity: str  # "prove" | "disprove"
    prompt: str
    theorem_name: str
    theorem_signature: str
    repl_expression: str = ""
    hints: tuple[str, ...] = ()
    starter_lean: str = ""
    seeds: tuple[SeedSolution, ...] = field(default_factory=tuple)

    @property
    def challenge_sha256(self) -> str:
        canonical = f"theorem {self.theorem_name} {self.theorem_signature}"
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]

    def starter_fitch(self) -> FitchScope:
        return lean_to_fitch(self.starter_lean or "  -- build derivation", theorem_signature=self.theorem_signature)

    def starter_sheet(self) -> Sheet:
        return lean_to_sheet(
            self.starter_lean or "  -- build derivation",
            theorem_name=self.theorem_name,
            theorem_signature=self.theorem_signature,
        )

    def to_summary(self, *, solved: bool = False) -> dict[str, Any]:
        return {
            "id": self.id,
            "theory": self.theory,
            "tier": self.tier,
            "title": self.title,
            "polarity": self.polarity,
            "prompt": self.prompt,
            "theorem_name": self.theorem_name,
            "theorem_signature": self.theorem_signature,
            "signature_math_json": expr_to_mathjson(self.theorem_signature),
            "challenge_sha256": self.challenge_sha256,
            "repl_expression": self.repl_expression,
            "solved": solved,
        }

    def to_detail(self, *, solved: bool = False) -> dict[str, Any]:
        base = self.to_summary(solved=solved)
        base["hints"] = list(self.hints)
        base["starter_lean"] = self.starter_lean
        base["starter_fitch"] = self.starter_fitch().to_dict()
        base["starter_sheet"] = self.starter_sheet().to_dict()
        return base


CURATED_SEQUENTS: tuple[SequentSpec, ...] = (
    # --- Theory 1: Fitch Logic ---
    SequentSpec(
        id="fitch_hypothetical_syllogism",
        theory="Fitch Logic",
        tier=1,
        title="Hypothetical Syllogism",
        polarity="prove",
        prompt=(
            "Given P → Q and Q → R, derive P → R by opening a Fitch subordinate proof "
            "assuming P and chaining Modus Ponens (→E) twice."
        ),
        theorem_name="sequent_hyp_syllogism",
        theorem_signature="{P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R",
        hints=(
            "Open a subordinate proof with `intro hp` to assume P.",
            "Derive `hq : Q` using `hpq hp`, then `exact hqr hq`.",
        ),
        starter_lean="  intro hp\n  have hq : Q := by exact hpq hp\n  exact hqr hq",
        seeds=(
            SeedSolution(
                author_label="Ada (Fitch)",
                style_cluster="human_fitch",
                lean_body="  intro hp\n  have hq : Q := by exact hpq hp\n  exact hqr hq",
                commentary="Explicit Fitch subordinate proof discharging P with intermediate line Q.",
                initial_clear_votes=8,
                initial_clever_votes=2,
            ),
            SeedSolution(
                author_label="Solver-7",
                style_cluster="agent_golf",
                lean_body="  exact fun p => hqr (hpq p)",
                commentary="Direct lambda composition.",
                initial_clear_votes=2,
                initial_clever_votes=9,
            ),
        ),
    ),
    SequentSpec(
        id="fitch_contrapositive",
        theory="Fitch Logic",
        tier=2,
        title="Constructive Contrapositive",
        polarity="prove",
        prompt=("Derive (P → Q) → (¬Q → ¬P) constructively without Classical.choice or double-negation elimination."),
        theorem_name="sequent_contrapositive",
        theorem_signature="{P Q : Prop} (hpq : P → Q) : ¬Q → ¬P",
        hints=(
            "¬P is definitionally `P → False`.",
            "Assume `hnq : ¬Q` and `hp : P` in nested subordinate proofs, derive `Q`, and apply `hnq`.",
        ),
        starter_lean="  intro hnq\n  intro hp\n  have hq : Q := by exact hpq hp\n  exact hnq hq",
        seeds=(
            SeedSolution(
                author_label="Noether",
                style_cluster="human_fitch",
                lean_body="  intro hnq\n  intro hp\n  have hq : Q := by exact hpq hp\n  exact hnq hq",
                commentary="Two nested Fitch hypotheses: ¬Q, then P, reaching ⊥ constructively.",
                initial_clear_votes=7,
                initial_clever_votes=3,
            ),
            SeedSolution(
                author_label="AutoTactic-42",
                style_cluster="agent_golf",
                lean_body="  exact fun hnq hp => hnq (hpq hp)",
                commentary="Term-mode contraposition.",
                initial_clear_votes=1,
                initial_clever_votes=6,
            ),
        ),
    ),
    SequentSpec(
        id="fitch_and_dist_or",
        theory="Fitch Logic",
        tier=3,
        title="Distributivity of ∧ over ∨",
        polarity="prove",
        prompt=(
            "Derive P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) using case elimination on the disjunction "
            "inside nested Fitch subordinate proofs."
        ),
        theorem_name="sequent_and_dist_or",
        theorem_signature="{P Q R : Prop} (h : P ∧ (Q ∨ R)) : (P ∧ Q) ∨ (P ∧ R)",
        hints=(
            "Split `h` into `hp : P` and `hqr : Q ∨ R` with `rcases h with ⟨hp, hq | hr⟩`.",
            "Use `Or.inl ⟨hp, hq⟩` and `Or.inr ⟨hp, hr⟩`.",
        ),
        starter_lean="  rcases h with ⟨hp, hq | hr⟩\n  · exact Or.inl ⟨hp, hq⟩\n  · exact Or.inr ⟨hp, hr⟩",
        seeds=(
            SeedSolution(
                author_label="Gentzen",
                style_cluster="human_fitch",
                lean_body=(
                    "  have hp : P := by exact h.1\n"
                    "  rcases h.2 with hq | hr\n"
                    "  · exact Or.inl ⟨hp, hq⟩\n"
                    "  · exact Or.inr ⟨hp, hr⟩"
                ),
                commentary="Extracts P once via ∧E1, then branches cleanly on Q ∨ R.",
                initial_clear_votes=9,
                initial_clever_votes=3,
            ),
            SeedSolution(
                author_label="Agent-Lean-9",
                style_cluster="agent_golf",
                lean_body="  rcases h with ⟨p, q | r⟩ <;> simp [*]",
                commentary="Combinator `<;> simp [*]` closes both branches in 1 line.",
                initial_clear_votes=2,
                initial_clever_votes=8,
            ),
        ),
    ),
    # --- Theory 2: Applied Algebra ---
    SequentSpec(
        id="alg_diff_squares",
        theory="Applied Algebra",
        tier=2,
        title="Difference of Squares",
        polarity="prove",
        prompt=(
            "Inspect `x^2 - a^2 = (x - a)*(x + a)` on the Explanaria domain canvas, then prove "
            "a² - b² = (a - b)(a + b) over ℤ via a `calc` chain or ring distributivity."
        ),
        theorem_name="sequent_diff_squares",
        theorem_signature="(a b : Int) : a * a - b * b = (a - b) * (a + b)",
        repl_expression="x^2 - a^2 = (x - a)*(x + a)",
        hints=("Expand `(a - b) * (a + b)` using `Int.sub_mul` and `Int.mul_add`, or cite `MathWars.int_sq_sub_sq`.",),
        starter_lean=("  calc\n    a * a - b * b = (a - b) * (a + b) := by exact MathWars.int_sq_sub_sq a b"),
        seeds=(
            SeedSolution(
                author_label="Emmy",
                style_cluster="human_fitch",
                lean_body=(
                    "  have h1 : (a - b) * (a + b) = (a - b) * a + (a - b) * b := by exact Int.mul_add (a - b) a b\n"
                    "  have h2 : (a - b) * a = a * a - b * a := by exact Int.sub_mul a b a\n"
                    "  have h3 : (a - b) * b = a * b - b * b := by exact Int.sub_mul a b b\n"
                    "  have h4 : b * a = a * b := by exact Int.mul_comm b a\n"
                    "  omega"
                ),
                commentary="Explicit ring distributivity steps showing why the cross terms ±ab cancel.",
                initial_clear_votes=10,
                initial_clever_votes=4,
            ),
            SeedSolution(
                author_label="OmegaBot",
                style_cluster="agent_golf",
                lean_body="  exact MathWars.int_sq_sub_sq a b",
                commentary="Direct prelude application.",
                initial_clear_votes=2,
                initial_clever_votes=5,
            ),
        ),
    ),
    SequentSpec(
        id="alg_am_gm_int",
        theory="Applied Algebra",
        tier=3,
        title="Integer AM-GM via Square Completion",
        polarity="prove",
        prompt=(
            "Graph `x^2 + a^2` against `2*a*x` on the Explanaria canvas and drag domain slider `a` "
            "to watch tangency at x = a. Prove ∀ a b : ℤ, 2ab ≤ a² + b² via (a - b)² ≥ 0."
        ),
        theorem_name="sequent_am_gm",
        theorem_signature="(a b : Int) : 2 * a * b ≤ a * a + b * b",
        repl_expression="2*a*x <= x^2 + a^2",
        hints=(
            "Introduce `have hsq : 0 ≤ (a - b) * (a - b) := by exact MathWars.int_sq_nonneg (a - b)`.",
            "Expand `(a - b) * (a - b)` via `MathWars.int_sub_sq a b`, then close with `omega`.",
        ),
        starter_lean=(
            "  have hsq : 0 ≤ (a - b) * (a - b) := by exact MathWars.int_sq_nonneg (a - b)\n"
            "  have hexp : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by exact MathWars.int_sub_sq a b\n"
            "  omega"
        ),
        seeds=(
            SeedSolution(
                author_label="Cauchy",
                style_cluster="human_fitch",
                lean_body=(
                    "  have hsq : 0 ≤ (a - b) * (a - b) := by exact MathWars.int_sq_nonneg (a - b)\n"
                    "  have hexp : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by exact MathWars.int_sub_sq a b\n"
                    "  omega"
                ),
                commentary="Completes the square (a - b)² ≥ 0 and rearranges linearly.",
                initial_clear_votes=11,
                initial_clever_votes=6,
            ),
            SeedSolution(
                author_label="FastSearch-v3",
                style_cluster="agent_golf",
                lean_body="  exact MathWars.int_am_gm a b",
                commentary="Single-call library discharge.",
                initial_clear_votes=1,
                initial_clever_votes=4,
            ),
        ),
    ),
    SequentSpec(
        id="alg_sum_of_squares_bound",
        theory="Applied Algebra",
        tier=3,
        title="Quadratic Cauchy-Schwarz Bound",
        polarity="prove",
        prompt=(
            "Plot `(x + a)^2` vs `2*(x^2 + a^2)` across the domain interval. Prove that for all "
            "integers a, b, (a + b)² ≤ 2(a² + b²)."
        ),
        theorem_name="sequent_sq_sum_bound",
        theorem_signature="(a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b)",
        repl_expression="(x + a)^2 <= 2*(x^2 + a^2)",
        hints=(
            "Use `MathWars.int_add_sq a b` to expand `(a + b)²`.",
            "Combine with AM-GM (`MathWars.int_am_gm a b`) and close with `omega`.",
        ),
        starter_lean=(
            "  have h1 : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by exact MathWars.int_add_sq a b\n"
            "  have h2 : 2 * a * b ≤ a * a + b * b := by exact MathWars.int_am_gm a b\n"
            "  omega"
        ),
        seeds=(
            SeedSolution(
                author_label="Schwarz",
                style_cluster="human_fitch",
                lean_body=(
                    "  have h1 : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by exact MathWars.int_add_sq a b\n"
                    "  have h2 : 2 * a * b ≤ a * a + b * b := by exact MathWars.int_am_gm a b\n"
                    "  omega"
                ),
                commentary="Direct application of (a+b)² expansion + AM-GM.",
                initial_clear_votes=9,
                initial_clever_votes=5,
            ),
            SeedSolution(
                author_label="ParallelogramBot",
                style_cluster="agent_golf",
                lean_body=(
                    "  have h1 := MathWars.int_add_sq a b\n"
                    "  have h2 := MathWars.int_sub_sq a b\n"
                    "  have h3 := MathWars.int_sq_nonneg (a - b)\n"
                    "  omega"
                ),
                commentary="Parallelogram law: (a+b)² + (a-b)² = 2(a²+b²) and (a-b)² ≥ 0.",
                initial_clear_votes=6,
                initial_clever_votes=12,
            ),
        ),
    ),
    # --- Theory 3: Number Theory ---
    SequentSpec(
        id="nt_even_square",
        theory="Number Theory",
        tier=2,
        title="Square of an Even Natural",
        polarity="prove",
        prompt="Prove constructively that if n is even (∃ k, n = 2k), then n² is also even.",
        theorem_name="sequent_even_sq",
        theorem_signature="(n : Nat) (h : ∃ k, n = 2 * k) : ∃ m, n * n = 2 * m",
        repl_expression="(2*x)^2",
        hints=(
            "Eliminate the existential witness with `rcases h with ⟨k, rfl⟩`.",
            "Supply witness `2 * k * k` via `refine ⟨2 * k * k, ?_⟩` and close with `omega`.",
        ),
        starter_lean="  rcases h with ⟨k, rfl⟩\n  refine ⟨2 * k * k, ?_⟩\n  grind",
        seeds=(
            SeedSolution(
                author_label="Euclid",
                style_cluster="human_fitch",
                lean_body=("  rcases h with ⟨k, hk⟩\n  rw [hk]\n  refine ⟨2 * k * k, ?_⟩\n  grind"),
                commentary="Rewrites n = 2k explicitly and exhibits m = 2k².",
                initial_clear_votes=8,
                initial_clever_votes=3,
            ),
        ),
    ),
    SequentSpec(
        id="nt_sum_odds",
        theory="Number Theory",
        tier=4,
        title="Sum of First n Odd Numbers",
        polarity="prove",
        prompt="Prove by Fitch induction that 1 + 3 + ... + (2n - 1) = n² (`MathWars.sumOdds n = n * n`).",
        theorem_name="sequent_sum_odds",
        theorem_signature="(n : Nat) : MathWars.sumOdds n = n * n",
        repl_expression="x^2 + 2*x + 1 = (x + 1)^2",
        hints=(
            "Run `induction n with | zero => rfl | succ k ih => ...`.",
            "Unfold `MathWars.sumOdds` with `simp only [MathWars.sumOdds]`, rewrite `ih`, and expand `(k+1)*(k+1)`.",
        ),
        starter_lean=(
            "  induction n with\n"
            "  | zero => rfl\n"
            "  | succ k ih =>\n"
            "    simp only [MathWars.sumOdds]\n"
            "    rw [ih]\n"
            "    have ha : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) * 1 := Nat.mul_add (k + 1) k 1\n"
            "    have hb : (k + 1) * k = k * k + 1 * k := Nat.add_mul k 1 k\n"
            "    omega"
        ),
        seeds=(
            SeedSolution(
                author_label="Pythagoras",
                style_cluster="human_fitch",
                lean_body=(
                    "  induction n with\n"
                    "  | zero => rfl\n"
                    "  | succ k ih =>\n"
                    "    simp only [MathWars.sumOdds]\n"
                    "    rw [ih]\n"
                    "    have ha : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) * 1 := Nat.mul_add (k + 1) k 1\n"
                    "    have hb : (k + 1) * k = k * k + 1 * k := Nat.add_mul k 1 k\n"
                    "    omega"
                ),
                commentary="Clean induction subordinate proof matching the gnomon identity k² + (2k + 1) = (k + 1)².",
                initial_clear_votes=10,
                initial_clever_votes=6,
            ),
        ),
    ),
    SequentSpec(
        id="nt_gauss_sum",
        theory="Number Theory",
        tier=4,
        title="Gauss Triangular Sum",
        polarity="prove",
        prompt=(
            "Prove by induction that 2 · (0 + 1 + ... + n) = n(n + 1), formalized as "
            "`2 * MathWars.sumTo n = n * (n + 1)`."
        ),
        theorem_name="sequent_gauss_sum",
        theorem_signature="(n : Nat) : 2 * MathWars.sumTo n = n * (n + 1)",
        repl_expression="x*(x + 1)/2",
        hints=(
            "Induct on `n`: base case is `rfl`.",
            "In `succ k ih`, unfold `MathWars.sumTo`, distribute `2 * (sumTo k + (k + 1))`, and apply `ih`.",
        ),
        starter_lean=(
            "  induction n with\n"
            "  | zero => rfl\n"
            "  | succ k ih =>\n"
            "    simp only [MathWars.sumTo]\n"
            "    have h1 : 2 * (MathWars.sumTo k + (k + 1)) = 2 * MathWars.sumTo k + 2 * (k + 1) := Nat.mul_add ..\n"
            "    rw [h1, ih]\n"
            "    grind"
        ),
        seeds=(
            SeedSolution(
                author_label="Gauss",
                style_cluster="human_fitch",
                lean_body=(
                    "  induction n with\n"
                    "  | zero => rfl\n"
                    "  | succ k ih =>\n"
                    "    simp only [MathWars.sumTo]\n"
                    "    have h1 : 2 * (MathWars.sumTo k + (k + 1)) = 2 * MathWars.sumTo k + 2 * (k + 1) := Nat.mul_add ..\n"
                    "    rw [h1, ih]\n"
                    "    grind"
                ),
                commentary="Explicit induction step showing k(k+1) + 2(k+1) = (k+1)(k+2).",
                initial_clear_votes=12,
                initial_clever_votes=7,
            ),
        ),
    ),
    # --- Theory 4: Prove or Disprove (Belnap A4 Countermodel & Refutation Arena) ---
    SequentSpec(
        id="disprove_cubic_ineq",
        theory="Prove or Disprove",
        tier=3,
        title="Break the Tightened AM-GM",
        polarity="disprove",
        prompt=(
            "Someone conjectured ∀ a b : ℤ, 3ab ≤ a² + b². Evaluate `3*a*x <= x^2 + a^2` under "
            "Belnap 4VL to spot the exact countermodel witness, then formally refute the claim!"
        ),
        theorem_name="sequent_disprove_3ab",
        theorem_signature=": ¬(∀ a b : Int, 3 * a * b ≤ a * a + b * b)",
        repl_expression="3*a*x <= x^2 + a^2",
        hints=(
            "At a = 1, b = 1: LHS is 3, RHS is 2.",
            "Introduce `intro h`, specialize `have h1 := h 1 1`, and finish with `omega`.",
        ),
        starter_lean="  intro h\n  have h1 := h 1 1\n  omega",
        seeds=(
            SeedSolution(
                author_label="Popper",
                style_cluster="human_fitch",
                lean_body="  intro h\n  have h1 : (3 : Int) * 1 * 1 ≤ 1 * 1 + 1 * 1 := by exact h 1 1\n  omega",
                commentary="Fitch ¬I subordinate proof instantiating the countermodel (a, b) = (1, 1).",
                initial_clear_votes=9,
                initial_clever_votes=5,
            ),
            SeedSolution(
                author_label="RefuteAgent-0",
                style_cluster="agent_golf",
                lean_body="  intro h; have := h 1 1; omega",
                commentary="Minimal 1-line refutation.",
                initial_clear_votes=2,
                initial_clever_votes=7,
            ),
        ),
    ),
    SequentSpec(
        id="disprove_euler_poly",
        theory="Prove or Disprove",
        tier=5,
        title="Refute Euler's Lucky Polynomial",
        polarity="disprove",
        prompt=(
            "Euler's polynomial `n² + n + 41` outputs primes for every n = 0..39! "
            "Probe `x^2 + x + 41` and formally refute the universal claim that "
            "41 never divides `MathWars.eulerPoly n`."
        ),
        theorem_name="sequent_disprove_euler",
        theorem_signature=": ¬(∀ n : Nat, ¬(41 ∣ MathWars.eulerPoly n))",
        repl_expression="x^2 + x + 41",
        hints=(
            "At n = 40, n² + n + 41 = 40(41) + 41 = 41².",
            "Use `intro h`, apply `h 40`, and provide witness `⟨41, by decide⟩`.",
        ),
        starter_lean="  intro h\n  exact h 40 ⟨41, by decide⟩",
        seeds=(
            SeedSolution(
                author_label="EulerGhost",
                style_cluster="human_fitch",
                lean_body=(
                    "  intro h\n  have hdiv : 41 ∣ MathWars.eulerPoly 40 := by exact ⟨41, by decide⟩\n  exact h 40 hdiv"
                ),
                commentary="Exhibits 40² + 40 + 41 = 41 × 41 directly inside a ¬I subordinate proof.",
                initial_clear_votes=11,
                initial_clever_votes=9,
            ),
        ),
    ),
    SequentSpec(
        id="prove_consecutive_even",
        theory="Prove or Disprove",
        tier=3,
        title="Consecutive Product Parity",
        polarity="prove",
        prompt="Prove that the product of any two consecutive natural numbers is divisible by 2: `∀ n : Nat, 2 ∣ n * (n + 1)`.",
        theorem_name="sequent_consecutive_even",
        theorem_signature="(n : Nat) : 2 ∣ n * (n + 1)",
        repl_expression="x*(x + 1)",
        hints=("Induct on `n` or split on parity, or inspect `MathWars.nat_mul_succ_even`.",),
        starter_lean="  exact MathWars.nat_mul_succ_even n",
        seeds=(
            SeedSolution(
                author_label="Dirichlet",
                style_cluster="human_fitch",
                lean_body=(
                    "  induction n with\n"
                    "  | zero => exact ⟨0, rfl⟩\n"
                    "  | succ k ih =>\n"
                    "    rcases ih with ⟨m, hm⟩\n"
                    "    refine ⟨m + k + 1, ?_⟩\n"
                    "    grind"
                ),
                commentary="Self-contained induction proof deriving the exact quotient m + k + 1.",
                initial_clear_votes=9,
                initial_clever_votes=4,
            ),
        ),
    ),
)

CURATED_SEQUENT_MAP: dict[str, SequentSpec] = {s.id: s for s in CURATED_SEQUENTS}
