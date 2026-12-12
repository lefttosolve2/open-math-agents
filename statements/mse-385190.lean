import Mathlib

/-!
# 1 / Σ_{τ=1}^{t} λ^{t−τ} = (1 − λ)/(1 − λ^t)

The question: show that `1 / Σ_{τ=1}^{t} λ^{t−τ} = (1 − λ)/(1 − λ^t)`. As the question notes, this fails at `λ = 1`; it is formalized for `0 < λ < 1` (the range the question gives) and `t ≥ 1`.

Source: https://math.stackexchange.com/questions/385190
-/

namespace OMA.S_mse_385190

theorem main : ∀ (l : ℝ) (t : ℕ), 0 < l → l < 1 → 1 ≤ t → 1 / ∑ τ ∈ Finset.Icc 1 t, l ^ (t - τ) = (1 - l) / (1 - l ^ t) := by
  sorry

end OMA.S_mse_385190
