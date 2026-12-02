import Mathlib

/-!
# gcd(a,b) = 1 and c | a+b imply gcd(a,c) = gcd(b,c) = 1

The question asks for a proof that if `gcd(a,b) = 1` and `c ∣ a + b` then `gcd(a,c) = gcd(b,c) = 1`.
Formalized here: for integers `a b c` with `Int.gcd a b = 1` and `c ∣ a + b`, `Int.gcd a c = 1` and `Int.gcd b c = 1`.

Source: https://math.stackexchange.com/questions/1576100
-/

namespace OMA.S_mse_1576100

theorem main : ∀ a b c : ℤ, Int.gcd a b = 1 → c ∣ a + b → Int.gcd a c = 1 ∧ Int.gcd b c = 1 := by
  sorry

end OMA.S_mse_1576100
