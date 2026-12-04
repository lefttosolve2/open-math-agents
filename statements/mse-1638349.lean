import Mathlib

/-!
# If the sum of n a_n converges then the sum of a_n converges

The question asks to prove that if `∑_{n≥1} n a_n` converges then `∑_{n≥1} a_n` converges, where the `a_n` are real and not necessarily positive.
Formalized here with convergence meaning convergence of partial sums, and the index shifted to start at 0: `∑_{n<N} (n+1) a_{n+1}` is the partial sum `∑_{k=1}^{N} k a_k`.

Source: https://math.stackexchange.com/questions/1638349
-/

namespace OMA.S_mse_1638349

theorem main : ∀ a : ℕ → ℝ, (∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * a (n + 1)) Filter.atTop (nhds L)) → ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, a (n + 1)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1638349
