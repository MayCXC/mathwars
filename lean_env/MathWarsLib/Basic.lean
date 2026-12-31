/-
  MathWarsLib.Basic — Lightweight, zero-Mathlib algebra & natural deduction prelude
  for fast (<500ms) sandboxed Lean 4 verification on Cloud Run.
-/

namespace MathWars

/-- Useful algebraic identities over Int and Nat for step-by-step Fitch & calc proofs. -/
theorem int_sq_sub_sq (a b : Int) : a * a - b * b = (a - b) * (a + b) := by
  omega

theorem int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  have h1 : (a + b) * (a + b) = (a + b) * a + (a + b) * b := Int.mul_add (a + b) a b
  have h2 : (a + b) * a = a * a + b * a := Int.add_mul a b a
  have h3 : (a + b) * b = a * b + b * b := Int.add_mul a b b
  have h4 : b * a = a * b := Int.mul_comm b a
  omega

theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  have h1 : (a - b) * (a - b) = (a - b) * a - (a - b) * b := Int.mul_sub (a - b) a b
  have h2 : (a - b) * a = a * a - b * a := Int.sub_mul a b a
  have h3 : (a - b) * b = a * b - b * b := Int.sub_mul a b b
  have h4 : b * a = a * b := Int.mul_comm b a
  omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hm : (-a) * (-a) = a * a := by simp
    rw [← hm]
    exact Int.mul_nonneg h' h'

theorem int_am_gm (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * a * b + b * b := int_sub_sq a b
  omega

theorem nat_even_sq (n : Nat) (h : ∃ k, n = 2 * k) : ∃ m, n * n = 2 * m := by
  rcases h with ⟨k, rfl⟩
  refine ⟨2 * k * k, ?_⟩
  omega

theorem nat_sum_double (n : Nat) :
    2 * ((List.range (n + 1)).foldl (· + ·) 0) = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : 2 * (List.foldl (· + ·) 0 (List.range (k + 1)) + (k + 1))
        = 2 * List.foldl (· + ·) 0 (List.range (k + 1)) + 2 * (k + 1) := Nat.mul_add ..
    rw [h1, ih]
    have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      have ha : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
      have hb : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
      have hc : (k + 1) * 2 = 2 * (k + 1) := Nat.mul_comm (k + 1) 2
      omega
    exact h2.symm

/-- Recursive arithmetic sum 0 + 1 + ... + n for clean induction Katas. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- Recursive odd sum 1 + 3 + ... + (2n - 1) = n^2. -/
def sumOdds : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdds n + (2 * n + 1)

/-- Simple integer quadratic evaluator for Prove-or-Disprove Katas. -/
def eulerPoly (n : Nat) : Nat := n * n + n + 41

/-- Helper lemma: product of two consecutive naturals is even. -/
theorem nat_mul_succ_even (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + k + 1, ?_⟩
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have ha : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
      have hb : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
      have hc : (k + 1) * 2 = 2 * (k + 1) := Nat.mul_comm (k + 1) 2
      omega
    omega

end MathWars
