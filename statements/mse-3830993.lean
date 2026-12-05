import Mathlib

/-!
# 2013 divides 2007^2013 - 1974^2013 - 1946^2013 + 1913^2013

The question asks about `N = 2007^2013 - 1974^2013 - 1946^2013 + 1913^2013`; the part formalized here is that `2013 ∣ N`. Pairing the terms gives factors `33` and `61`, and `2013 = 33·61`.

Source: https://math.stackexchange.com/questions/3830993
-/

namespace OMA.S_mse_3830993

theorem main : (2013 : ℤ) ∣ 2007 ^ 2013 - 1974 ^ 2013 - 1946 ^ 2013 + 1913 ^ 2013 := by
  sorry

end OMA.S_mse_3830993
