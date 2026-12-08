import Mathlib

/-!
# In ℤ the ideal (6) is radical but not prime

The question: give an ideal in an integral domain that is radical but not prime (the asker tried `(x(x − 1))` in `ℝ[x]`). Stated: there is an integral domain with an ideal that is radical and not prime; the example is `(6) ⊆ ℤ`. If `6 ∣ xⁿ` then `2 ∣ x` and `3 ∣ x`, so `6 ∣ x`; but `2·3 ∈ (6)` with `2, 3 ∉ (6)`.

Source: https://math.stackexchange.com/questions/252813
-/

namespace OMA.S_mse_252813

theorem main : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (I : Ideal R), I.IsRadical ∧ ¬ I.IsPrime := by
  sorry

end OMA.S_mse_252813
