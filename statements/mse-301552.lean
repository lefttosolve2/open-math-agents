import Mathlib

/-!
# a^(2^n) ≡ 1 mod 2^(n+2) for odd a

The question asks for a proof that `a^(2^n) ≡ 1 (mod 2^(n+2))` for odd `a` and `n ≥ 1`.
Formalized here: for every natural number `n` (so the exponent index is `n + 1`) and odd integer `a`, `a ^ 2 ^ (n + 1) ≡ 1 [ZMOD 2 ^ (n + 3)]`.

Source: https://math.stackexchange.com/questions/301552
-/

namespace OMA.S_mse_301552

theorem main : ∀ n : ℕ, ∀ a : ℤ, Odd a → a ^ (2 ^ (n + 1)) ≡ 1 [ZMOD 2 ^ (n + 3)] := by
  sorry

end OMA.S_mse_301552
