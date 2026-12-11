import OMAStatements.S_mse_1258293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1258293.main := by
  intro p a b hp hb
  haveI := Fact.mk hp
  have hb' : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨(-(a : ZMod p) / (b : ZMod p)).val, ZMod.val_lt _, fun n => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have key : (a : ZMod p) + (n : ZMod p) * b = 0 ↔ (n : ZMod p) = -(a : ZMod p) / (b : ZMod p) := by
    rw [eq_div_iff hb']
    constructor <;> intro h <;> linear_combination h
  rw [key]
  conv_lhs => rw [← ZMod.natCast_zmod_val (-(a : ZMod p) / (b : ZMod p))]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt _)]
