import Mathlib

/-!
# x ↦ √|x| is uniformly continuous on ℝ but not Lipschitz

The question: give a function that is uniformly continuous on `ℝ` but not Lipschitz continuous. Stated with the witness `f(x) = √|x|`. For `s, t ≥ 0`, `(√s − √t)² ≤ |s − t|`, and `||a| − |b|| ≤ |a − b|`, so `|a − b| < ε²` gives `|f(a) − f(b)| < ε`. A Lipschitz constant `K` would give `1/(K + 1) = f(1/(K + 1)²) − f(0) ≤ K/(K + 1)²`, that is `K + 1 ≤ K`.

Source: https://math.stackexchange.com/questions/69457
-/

namespace OMA.S_mse_69457

theorem main : ∃ f : ℝ → ℝ, UniformContinuous f ∧ ∀ K : NNReal, ¬ LipschitzWith K f := by
  sorry

end OMA.S_mse_69457
