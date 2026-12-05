import Mathlib

/-!
# If p = 4n − 1 is prime and p divides x² + y², then p divides x and y

The question: prove that if `p = 4n − 1` is a prime and `x² + y² ≡ 0 (mod p)`, then `x ≡ 0` and `y ≡ 0 (mod p)`. The proof works in `ZMod p`, where `−1` is not a square when `p ≡ 3 (mod 4)`.

Source: https://math.stackexchange.com/questions/3190063
-/

namespace OMA.S_mse_3190063

theorem main : ∀ (p n : ℕ), p.Prime → p = 4 * n - 1 → ∀ x y : ℤ, (p : ℤ) ∣ x ^ 2 + y ^ 2 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  sorry

end OMA.S_mse_3190063
