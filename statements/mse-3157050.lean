import Mathlib

/-!
# If (xₙ) is bounded above and xₙ₊₁ − xₙ ≥ αₙ with Σ αₙ convergent, then (xₙ) converges

The question: `(xₙ)` is bounded above and `xₙ₊₁ − xₙ ≥ αₙ`, where the partial sums of `Σ αₖ` converge; prove `(xₙ)` converges. Indices start at `0`. With `sₙ = Σ_{k<n} αₖ`, `yₙ = xₙ − sₙ` is increasing and bounded above (convergent `sₙ` is bounded below), so it converges, and `xₙ = yₙ + sₙ`.

Source: https://math.stackexchange.com/questions/3157050
-/

namespace OMA.S_mse_3157050

theorem main : ∀ x α : ℕ → ℝ, BddAbove (Set.range x) → (∀ n, α n ≤ x (n + 1) - x n) → (∃ S : ℝ, Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, α k) Filter.atTop (nhds S)) → ∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_3157050
