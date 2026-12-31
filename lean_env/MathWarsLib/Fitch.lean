import MathWarsLib.Basic

/-
  MathWarsLib.Fitch — Natural deduction & algebraic Fitch helper lemmas.
  All lemmas keep standard axioms cleanly inspectable via `#print axioms`.
-/

namespace MathWars.Fitch

theorem modus_ponens {P Q : Prop} (hpq : P → Q) (hp : P) : Q := hpq hp
theorem and_intro {P Q : Prop} (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩
theorem and_elim_left {P Q : Prop} (h : P ∧ Q) : P := h.1
theorem and_elim_right {P Q : Prop} (h : P ∧ Q) : Q := h.2
theorem or_intro_left {P Q : Prop} (hp : P) : P ∨ Q := Or.inl hp
theorem or_intro_right {P Q : Prop} (hq : Q) : P ∨ Q := Or.inr hq
theorem or_elim {P Q R : Prop} (h : P ∨ Q) (hl : P → R) (hr : Q → R) : R := Or.elim h hl hr
theorem neg_intro {P : Prop} (h : P → False) : ¬P := h
theorem neg_elim {P : Prop} (hnp : ¬P) (hp : P) : False := hnp hp
theorem ex_falso {P : Prop} (hf : False) : P := False.elim hf
theorem double_neg_elim {P : Prop} (h : ¬¬P) : P := Classical.byContradiction h
theorem contrapositive {P Q : Prop} (h : P → Q) : ¬Q → ¬P := fun hnq hp => hnq (h hp)

end MathWars.Fitch
