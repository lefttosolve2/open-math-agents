import Mathlib

/-! # MathOverflow 303716: Lemma 2.1 of Videla's paper, as quoted in the question
Reading taken: the asker doubts Lemma 2.1 and asks whether the doubt is right. `main` states the
lemma exactly as quoted, so a disproof confirms the doubt.
* The field is F = F_2 (`ZMod 2`), which the question says suffices. The general lemma over finite
  fields of characteristic 2 includes this case.
* `x ∈ {t^(2^s) : s ≥ 1}` is read with a natural number exponent `k ≥ 1` (renamed from `s`,
  because `s` is also one of the existential witnesses).
* The equations involve `x⁻¹`, so the right-hand side includes `x ≠ 0`.
* `u, v, w, s` range over F(t), and all four equations hold simultaneously.
-/

namespace OMA.S_mo_303716

theorem main : ∀ x : RatFunc (ZMod 2),
    (∃ k : ℕ, 1 ≤ k ∧ x = RatFunc.X ^ (2 ^ k)) ↔
    (x ≠ 0 ∧ ∃ u v w s : RatFunc (ZMod 2),
      x + RatFunc.X = u ^ 2 + u ∧
      u = w ^ 2 + RatFunc.X ∧
      x⁻¹ + (RatFunc.X)⁻¹ = v ^ 2 + v ∧
      v = s ^ 2 + (RatFunc.X)⁻¹) := by
  sorry

end OMA.S_mo_303716
