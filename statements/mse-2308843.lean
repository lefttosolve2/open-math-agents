import Mathlib

/-!
# Σ_{i=1}^n i² is O(n³)

The question: show that `Σ_{i=1}^n i²` is `O(n³)`. Stated with Mathlib big-O notation as `n → ∞` over the naturals, the sum taken in the reals.

Source: https://math.stackexchange.com/questions/2308843
-/

namespace OMA.S_mse_2308843

theorem main : (fun n : ℕ => ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ)) ^ 2) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  sorry

end OMA.S_mse_2308843
