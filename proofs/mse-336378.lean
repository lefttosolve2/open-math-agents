import OMAStatements.S_mse_336378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_336378.main := by
  rintro ⟨x, hx⟩
  have h3 : x ^ 8 ≡ 5 [ZMOD 3] := Int.ModEq.of_mul_right 11 hx
  have hz := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr h3
  push_cast at hz
  have key : ∀ a : ZMod 3, a ^ 8 ≠ 5 := by decide
  exact key _ hz
