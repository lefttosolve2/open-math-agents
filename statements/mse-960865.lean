import Mathlib

/-!
# 2 is a primitive root modulo 37

The question asks how to prove that `2` is a primitive root mod `37`.
Formalized here as: the multiplicative order of `2` in `ZMod 37` is `36`.

Source: https://math.stackexchange.com/questions/960865
-/

namespace OMA.S_mse_960865

theorem main : orderOf (2 : ZMod 37) = 36 := by
  sorry

end OMA.S_mse_960865
