import Mathlib

/-!
# n! divides 2^n times the product of the first n odd numbers

The question asks to prove `n! ∣ 2^n ∏_{i=1}^{n} (2i-1)`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/311239
-/

namespace OMA.S_mse_311239

theorem main : ∀ n : ℕ, Nat.factorial n ∣ 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 * i - 1) := by
  sorry

end OMA.S_mse_311239
