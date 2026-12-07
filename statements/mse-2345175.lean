import Mathlib

/-!
# If c⁴ is not divisible by 16, then c is odd

The question: prove that if `c⁴` is not divisible by `16` then `c` is odd, and find what is wrong with a contrapositive proof. Stated for integers `c`. If `c = 2k` is even, `c⁴ = 16k⁴`.

Source: https://math.stackexchange.com/questions/2345175
-/

namespace OMA.S_mse_2345175

theorem main : ∀ c : ℤ, ¬ (16 : ℤ) ∣ c ^ 4 → Odd c := by
  sorry

end OMA.S_mse_2345175
