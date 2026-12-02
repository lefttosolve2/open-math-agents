import Mathlib

/-!
# A regular n-gon has 2n symmetries

The question asks why the symmetry group of a regular `n`-gon has `2n` elements.
Formalized here: the dihedral group of order `2n` has `Nat.card = 2 n`.

Source: https://math.stackexchange.com/questions/1701781
-/

namespace OMA.S_mse_1701781

theorem main : ∀ n : ℕ, Nat.card (DihedralGroup n) = 2 * n := by
  sorry

end OMA.S_mse_1701781
