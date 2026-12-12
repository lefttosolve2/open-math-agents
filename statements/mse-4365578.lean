import Mathlib

/-!
# a v = 0 implies a = 0 or v = 0

The question asks for a proof that if `a v = 0` for a scalar `a` and a vector `v` then `a = 0` or `v = 0`.
Formalized here: for a vector space `V` over a field `K`, `a • v = 0` implies `a = 0 ∨ v = 0`.

Source: https://math.stackexchange.com/questions/4365578
-/

namespace OMA.S_mse_4365578

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (a : K) (v : V), a • v = 0 → a = 0 ∨ v = 0 := by
  sorry

end OMA.S_mse_4365578
