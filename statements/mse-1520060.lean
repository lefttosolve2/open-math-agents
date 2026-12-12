import Mathlib

/-!
# If n ≡ 3 (mod 6) then 36 ∣ n² + 27

The question asks to prove, for every integer `n`, that if `n ≡ 3 (mod 6)` then `36 ∣ n² + 27`.

Source: https://math.stackexchange.com/questions/1520060
-/

namespace OMA.S_mse_1520060

theorem main : ∀ n : ℤ, n ≡ 3 [ZMOD 6] → (36 : ℤ) ∣ n ^ 2 + 27 := by
  sorry

end OMA.S_mse_1520060
