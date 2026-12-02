import Mathlib

/-!
# a and a^-1 have the same order in the units of Z_n

The question asks for a proof that `a` and `a⁻¹` have the same order in `ℤ_n`.
Formalized here: for a unit `a` of `ZMod n`, `orderOf a⁻¹ = orderOf a`.

Source: https://math.stackexchange.com/questions/1293647
-/

namespace OMA.S_mse_1293647

theorem main : ∀ (n : ℕ) (a : (ZMod n)ˣ), orderOf a⁻¹ = orderOf a := by
  sorry

end OMA.S_mse_1293647
