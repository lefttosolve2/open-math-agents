import Mathlib

/-!
# Abel's test: if ∑ aₙ converges and (bₙ) is monotone and bounded, then ∑ aₙbₙ converges

The question: if `∑ aₙ` is convergent and `(bₙ)` is a monotone bounded sequence, prove `∑ aₙbₙ` is convergent. Convergence of a real series is stated as convergence of its partial sums (Mathlib's `Summable` would mean absolute convergence). `bₙ → B` by monotone convergence; `aₙbₙ = (bₙ − B)aₙ + B aₙ`, and the first series converges by Dirichlet's test, since `bₙ − B` is monotone with limit `0` and the partial sums of `∑ aₙ` are bounded.

Source: https://math.stackexchange.com/questions/2316374
-/

namespace OMA.S_mse_2316374

theorem main : ∀ a b : ℕ → ℝ, (∃ A, Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds A)) → (Monotone b ∨ Antitone b) → BddAbove (Set.range b) → BddBelow (Set.range b) → ∃ L, Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a i * b i) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2316374
