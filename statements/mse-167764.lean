import Mathlib

/-!
# Some continuous map sends (0, 1) onto [0, 1], but no continuous injective one does

The question: (A) is there a continuous function from `(0, 1)` onto `[0, 1]`, and (B) is there a continuous one-to-one function from `(0, 1)` onto `[0, 1]`? Both are stated, for functions `ℝ → ℝ` continuous on `(0, 1)`. (A) yes: `x ↦ (1 − cos 4πx)/2` takes values in `[0, 1]` and, by the intermediate value theorem on `[1/4, 1/2]`, every value in `[0, 1]`. (B) no: if `f(a) = 0` with `a ∈ (0, 1)`, then `f > 0` at `a/2` and `(a + 1)/2`, and a small positive value is taken once on each side of `a`.

Source: https://math.stackexchange.com/questions/167764
-/

namespace OMA.S_mse_167764

theorem main : (∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioo 0 1) ∧ f '' Set.Ioo 0 1 = Set.Icc 0 1) ∧ ¬ ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioo 0 1) ∧ Set.InjOn f (Set.Ioo 0 1) ∧ f '' Set.Ioo 0 1 = Set.Icc 0 1 := by
  sorry

end OMA.S_mse_167764
