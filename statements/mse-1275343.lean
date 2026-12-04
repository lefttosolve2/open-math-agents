import Mathlib

/-!
# Max of |a| + |b| + |c| when |ax^2 + bx + c| <= 1 on [0, 1] is 17

The question asks to prove that if `p(x) = ax^2 + bx + c` has real coefficients and `|p(x)| ≤ 1` for all `x ∈ [0, 1]`, then the maximum possible value of `|a| + |b| + |c|` is `17`.
Formalized here as `IsGreatest` of the set of such values.

Source: https://math.stackexchange.com/questions/1275343
-/

namespace OMA.S_mse_1275343

theorem main : IsGreatest {s : ℝ | ∃ a b c : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, |a * x ^ 2 + b * x + c| ≤ 1) ∧ s = |a| + |b| + |c|} 17 := by
  sorry

end OMA.S_mse_1275343
