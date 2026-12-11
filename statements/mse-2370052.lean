import Mathlib

/-!
# No eight-digit palindrome is prime

How many `8`-digit palindromes are prime? None: the palindrome with digits `a b c d d c b a` equals
`10000001a + 1000010b + 100100c + 11000d`, which is divisible by `11`.

Source: https://math.stackexchange.com/questions/2370052
-/

namespace OMA.S_mse_2370052

theorem main : ∀ a b c d : ℕ, 1 ≤ a → a ≤ 9 → b ≤ 9 → c ≤ 9 → d ≤ 9 →
    ¬ Nat.Prime (a * 10000001 + b * 1000010 + c * 100100 + d * 11000) := by
  sorry

end OMA.S_mse_2370052
