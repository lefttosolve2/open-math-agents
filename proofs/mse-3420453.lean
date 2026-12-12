import OMAStatements.S_mse_3420453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3420453.main := by
  rintro ⟨x, hx⟩
  have h9 : x ^ 99 + x ^ 3 ≡ 8 [ZMOD 9] := Int.ModEq.of_dvd ⟨3 ^ 18, by norm_num⟩ hx
  rw [show x ^ 99 = ((x ^ 3) ^ 3) ^ 11 by ring] at h9
  have hz := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr h9
  push_cast at hz
  have key : ∀ a : ZMod 9, ((a ^ 3) ^ 3) ^ 11 + a ^ 3 ≠ 8 := by decide
  exact key _ hz
