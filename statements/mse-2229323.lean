import Mathlib

/-!
# Uniform continuity sends sequences with |pₙ − qₙ| → 0 to |f(pₙ) − f(qₙ)| → 0

The question: if `f` is uniformly continuous on `D`, `pₙ, qₙ ∈ D` and `|pₙ − qₙ| → 0`, show `|f(pₙ) − f(qₙ)| → 0`. Formalized for `f : ℝ → ℝ` uniformly continuous on `D ⊆ ℝ`. Given `ε`, uniform continuity gives `δ`, and eventually `|pₙ − qₙ| < δ`.

Source: https://math.stackexchange.com/questions/2229323
-/

namespace OMA.S_mse_2229323

theorem main : ∀ (f : ℝ → ℝ) (D : Set ℝ), UniformContinuousOn f D → ∀ p q : ℕ → ℝ, (∀ n, p n ∈ D) → (∀ n, q n ∈ D) → Filter.Tendsto (fun n => |p n - q n|) Filter.atTop (nhds 0) → Filter.Tendsto (fun n => |f (p n) - f (q n)|) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2229323
