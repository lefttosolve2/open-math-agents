import Mathlib

/-!
# max{x², cos x} attains a minimum on [0, π/2]

The question asks to prove that `f(x) = max{x², cos x}` attains a minimum on `[0, π/2]`.
Formalized here: some `x` in the interval has `f x ≤ f y` for all `y` in it.

Source: https://math.stackexchange.com/questions/1244541
-/

namespace OMA.S_mse_1244541

theorem main : ∃ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 2), max (x ^ 2) (Real.cos x) ≤ max (y ^ 2) (Real.cos y) := by
  sorry

end OMA.S_mse_1244541
