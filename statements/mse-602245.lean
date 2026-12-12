import Mathlib

/-!
# Cesàro means of a convergent sequence converge to the same limit

The question asks to prove that `x_n → L` implies `(1/N) Σ_{n ≤ N} x_n → L`.
Formalized here for real sequences, averaging the first `N` terms `x 0, …, x (N-1)`.

Source: https://math.stackexchange.com/questions/602245
-/

namespace OMA.S_mse_602245

theorem main : ∀ (x : ℕ → ℝ) (L : ℝ), Filter.Tendsto x Filter.atTop (nhds L) → Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, x i) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_602245
