import Mathlib

/-!
# Inverse of a modulo p^k when am + b = 1 and p ∣ b

The question asks to prove that if `p` is a prime and `a, b` are integers with `p ∣ b` and `am + b = 1`, then `x ≡ m(1 + b + b^2 + ⋯ + b^(k-1)) (mod p^k)` is the solution of `ax ≡ 1 (mod p^k)`. Formalized as: this `x` solves the congruence, and every solution `y` is congruent to it.

Source: https://math.stackexchange.com/questions/795273
-/

namespace OMA.S_mse_795273

theorem main : ∀ (p : ℕ) (a b m : ℤ) (k : ℕ), p.Prime → (p : ℤ) ∣ b → a * m + b = 1 → (a * (m * ∑ i ∈ Finset.range k, b ^ i) ≡ 1 [ZMOD (p : ℤ) ^ k] ∧ ∀ y : ℤ, a * y ≡ 1 [ZMOD (p : ℤ) ^ k] → y ≡ m * ∑ i ∈ Finset.range k, b ^ i [ZMOD (p : ℤ) ^ k]) := by
  sorry

end OMA.S_mse_795273
