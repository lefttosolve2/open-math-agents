import Mathlib

/-!
# (2n ones) minus (n twos) is a perfect square

The question asks to prove that the number written with `2n` digits `1`, minus the number written with `n` digits `2`, is a perfect square. Formalized with `11…1 = ∑_{i<k} 10^i`; the square is `(33…3)^2` with `n` threes.

Source: https://math.stackexchange.com/questions/2627662
-/

namespace OMA.S_mse_2627662

theorem main : ∀ n : ℕ, IsSquare (∑ i ∈ Finset.range (2 * n), 10 ^ i - 2 * ∑ i ∈ Finset.range n, 10 ^ i) := by
  sorry

end OMA.S_mse_2627662
