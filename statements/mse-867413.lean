import Mathlib

/-!
# A prime p ≡ 2 (mod 3) dividing a² + ab + b² divides both a and b

The question: let `p` be a prime of the form `3k + 2` that divides `a² + ab + b²` for integers `a, b`. Prove that `p` divides `a` and `b`. If `p ∤ b`, then `x = a/b` in `ZMod p` satisfies `x² + x + 1 = 0`, so `x` has order `3`, which forces `3 ∣ p − 1`.

Source: https://math.stackexchange.com/questions/867413
-/

namespace OMA.S_mse_867413

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → p % 3 = 2 → (p : ℤ) ∣ a ^ 2 + a * b + b ^ 2 → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  sorry

end OMA.S_mse_867413
