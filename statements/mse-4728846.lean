import Mathlib

/-!
# 1! + 2! + ... + n! ≡ 9 (mod 12) for n ≥ 4

The question asks to prove that `∑_{i=1}^{n} i! ≡ 9 (mod 12)` for all `n ≥ 4`.

Source: https://math.stackexchange.com/questions/4728846
-/

namespace OMA.S_mse_4728846

theorem main : ∀ n : ℕ, 4 ≤ n → (∑ i ∈ Finset.Icc 1 n, Nat.factorial i) % 12 = 9 := by
  sorry

end OMA.S_mse_4728846
