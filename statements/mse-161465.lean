import Mathlib

/-!
# a^φ(b) + b^φ(a) ≡ 1 mod ab for coprime a, b

If `a` and `b` are relatively prime positive integers, then `a^φ(b) + b^φ(a) ≡ 1 (mod ab)`.

Source: https://math.stackexchange.com/questions/161465
-/

namespace OMA.S_mse_161465

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a * b] := by
  sorry

end OMA.S_mse_161465
