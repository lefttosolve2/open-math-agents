import Mathlib

/-!
# Decomposing `n = a + b` with `a^a b^b ≢ n^n (mod p)`

Source: https://mathoverflow.net/questions/71491
Credit: @marcusbuffett

Question (MathOverflow 71491, 2011). Given any positive integer `n` and prime number `p`, can
one always write `n` as a sum `a + b` of positive integers so that `a^a b^b` is not congruent to
`n^n` modulo `p`?

`main` states the negative answer, even after excluding the small cases `n = 1` (which has no
decomposition at all) and `n = 2`: it is not true that for every integer `n ≥ 3` and every
prime `p` there are positive integers `a, b` with `a + b = n` and `a^a b^b ≢ n^n (mod p)`.
-/

namespace OMA.S_mo_71491

/-- It is not true that every `n ≥ 3` can be written as `n = a + b` with `a, b` positive and
`a^a * b^b ≢ n^n (mod p)`, for every prime `p`. -/
theorem main :
    ¬ ∀ n p : ℕ, 3 ≤ n → p.Prime →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ ¬ (a ^ a * b ^ b ≡ n ^ n [MOD p]) := by
  sorry

end OMA.S_mo_71491
