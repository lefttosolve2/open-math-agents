import Mathlib

/-!
# Sum of an arithmetic progression

The question asks for the sum of an arithmetic progression.
Formalized here: `Σ_{k=0}^{n-1} (a + k d) = n a + n (n-1) d / 2`.

Source: https://math.stackexchange.com/questions/1565738
-/

namespace OMA.S_mse_1565738

theorem main : ∀ (a d : ℝ) (n : ℕ), Finset.sum (Finset.range n) (fun k : ℕ => a + (k : ℝ) * d) = (n : ℝ) * a + (n : ℝ) * ((n : ℝ) - 1) * d / 2 := by
  sorry

end OMA.S_mse_1565738
