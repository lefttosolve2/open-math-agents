import Mathlib

/-!
# The sum of k · C(k-1, 9) for k from 10 to 20

The question asks to simplify `∑_{k=10}^{20} k C(k-1, 9)`.
Formalized here: the sum equals `10 * C(21, 11)`.

Source: https://math.stackexchange.com/questions/3764090
-/

namespace OMA.S_mse_3764090

theorem main : ∑ k ∈ Finset.Icc 10 20, k * Nat.choose (k - 1) 9 = 10 * Nat.choose 21 11 := by
  sorry

end OMA.S_mse_3764090
