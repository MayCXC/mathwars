/-
  MathWarsLib.Basic: Lightweight, zero-Mathlib algebra & natural deduction prelude
  for fast (<500ms) sandboxed Lean 4.37.1 verification on Cloud Run.
-/

namespace MathWars

/-- Algebraic identities over Int and Nat for step-by-step Fitch & calc derivations. -/
theorem int_sq_sub_sq (a b : Int) : a * a - b * b = (a - b) * (a + b) := by
  grind

theorem int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  grind

theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  grind

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -a := by omega
    have h2 : (-a) * (-a) = a * a := by grind
    rw [← h2]
    exact Int.mul_nonneg h1 h1

theorem int_am_gm (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * a * b + b * b := int_sub_sq a b
  grind

theorem nat_even_sq (n : Nat) (h : ∃ k, n = 2 * k) : ∃ m, n * n = 2 * m := by
  rcases h with ⟨k, rfl⟩
  refine ⟨2 * k * k, ?_⟩
  grind

/-- Recursive arithmetic sum 0 + 1 + ... + n for induction Sequents. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- Recursive odd sum 1 + 3 + ... + (2n - 1) = n^2. -/
def sumOdds : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdds n + (2 * n + 1)

/-- Simple quadratic evaluator for Euler countermodel Sequents. -/
def eulerPoly (n : Nat) : Nat := n * n + n + 41

/-- Product of two consecutive naturals is even. -/
theorem nat_mul_succ_even (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + k + 1, ?_⟩
    grind

end MathWars
