import Mathlib

/-!
# If ∑(7Xₙ₊₁ + Xₙ) converges and Xₙ → 0, then ∑Xₙ converges

The question: `Xₙ` is a real sequence; if `∑ (7X_{n+1} + X_n)` converges and `Xₙ → 0`, show that `∑ Xₙ` converges. Convergence of a series is read as convergence of its partial sums, indexed from `0`. `∑_{n<N} (7X_{n+1} + X_n) = 8∑_{n<N} X_n + 7X_N − 7X_0`.

Source: https://math.stackexchange.com/questions/3557839
-/

namespace OMA.S_mse_3557839

theorem main : ∀ (X : ℕ → ℝ) (S : ℝ), Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, (7 * X (n + 1) + X n)) Filter.atTop (nhds S) → Filter.Tendsto X Filter.atTop (nhds 0) → ∃ T : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, X n) Filter.atTop (nhds T) := by
  sorry

end OMA.S_mse_3557839
