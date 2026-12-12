import Mathlib

/-!
# If inf A > 0, then sup {1/x : x ∈ A} = 1/inf A

The question: assume `inf A > 0` and let `A′ = {1/x : x ∈ A}`; show that `sup A′ = 1/inf A`. In Lean `inf A > 0` already forces `A` nonempty and bounded below. Every `x ∈ A` has `x ≥ inf A > 0`, so `1/x ≤ 1/inf A`; for `0 < w < 1/inf A` some `x ∈ A` is below `1/w`, and then `1/x > w`.

Source: https://math.stackexchange.com/questions/316706
-/

namespace OMA.S_mse_316706

theorem main : ∀ A : Set ℝ, 0 < sInf A → sSup ((fun x => 1 / x) '' A) = 1 / sInf A := by
  sorry

end OMA.S_mse_316706
