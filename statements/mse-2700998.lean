import Mathlib

/-!
# The least n with x^n ≡ 1 (mod 101) for every x from 2 to 40 is 100

The question: find the smallest positive integer `n` such that `x^n ≡ 1 (mod 101)` for every integer `x` between `2` and `40`. The answer is `100`: Fermat gives `x^100 ≡ 1`, and `2` already has order `100` modulo `101`.

Source: https://math.stackexchange.com/questions/2700998
-/

namespace OMA.S_mse_2700998

theorem main : IsLeast {n : ℕ | 0 < n ∧ ∀ x : ℕ, 2 ≤ x → x ≤ 40 → x ^ n % 101 = 1} 100 := by
  sorry

end OMA.S_mse_2700998
