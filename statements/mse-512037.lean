import Mathlib

/-!
# Equal row sums m make m divide the determinant

The question takes an `n × n` integer matrix whose rows all sum to `m` and asks to show that `m` divides `det A`.
Formalized here for `n ≥ 1` (written as `Fin (n + 1)`); for the empty matrix the determinant is `1` and the claim fails.

Source: https://math.stackexchange.com/questions/512037
-/

namespace OMA.S_mse_512037

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (m : ℤ), (∀ i, ∑ j, A i j = m) → m ∣ A.det := by
  sorry

end OMA.S_mse_512037
