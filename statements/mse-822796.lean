import Mathlib

/-!
# If 2^7 ≡ 2 and 3^7 ≡ 3 mod n then a^7 ≡ a mod n for all a

The question asks to prove that if `2^7 ≡ 2` and `3^7 ≡ 3 (mod n)` then `a^7 ≡ a (mod n)` for every integer `a`.
Formalized here: for `n > 0` with `2 ^ 7 ≡ 2 [MOD n]` and `3 ^ 7 ≡ 3 [MOD n]`, every integer `a` satisfies `a ^ 7 ≡ a [ZMOD n]`.

Source: https://math.stackexchange.com/questions/822796
-/

namespace OMA.S_mse_822796

theorem main : ∀ n : ℕ, 0 < n → 2 ^ 7 ≡ 2 [MOD n] → 3 ^ 7 ≡ 3 [MOD n] → ∀ a : ℤ, a ^ 7 ≡ a [ZMOD n] := by
  sorry

end OMA.S_mse_822796
