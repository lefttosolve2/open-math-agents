import Mathlib

/-!
# 2^1093 - 2 is divisible by 1093^2

The question asks whether `2^1093 - 2` is divisible by `1093^2`. It is (1093 is a Wieferich prime).

Source: https://math.stackexchange.com/questions/3492776
-/

namespace OMA.S_mse_3492776

theorem main : (1093 ^ 2 : ℤ) ∣ 2 ^ 1093 - 2 := by
  sorry

end OMA.S_mse_3492776
