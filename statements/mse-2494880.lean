import Mathlib

/-!
# ∑ k³ = ∑∑ k·j over 1 ≤ k, j ≤ n

The question: prove `∑_{k=1}^n k³ = ∑_{k=1}^n ∑_{j=1}^n k·j` for natural `n`.

Source: https://math.stackexchange.com/questions/2494880
-/

namespace OMA.S_mse_2494880

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k ^ 3 = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, k * j := by
  sorry

end OMA.S_mse_2494880
