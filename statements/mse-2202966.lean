import Mathlib

/-!
# An onto ring homomorphism from an integral domain need not have a domain as image

The question: let `f : R → S` be a ring homomorphism; prove or disprove that if `f` is onto and `R` is an integral domain, then `S` is an integral domain. It is false: the reduction `ℤ → ℤ/4ℤ` is onto, `ℤ` is a domain, and `2 · 2 = 0` in `ℤ/4ℤ`.

Source: https://math.stackexchange.com/questions/2202966
-/

namespace OMA.S_mse_2202966

theorem main : ∃ f : ℤ →+* ZMod 4, Function.Surjective f ∧ IsDomain ℤ ∧ ¬ IsDomain (ZMod 4) := by
  sorry

end OMA.S_mse_2202966
