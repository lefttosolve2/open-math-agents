import OMAStatements.S_mo_284804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284804.main := by
  intro n δ hn hco x c
  have : NeZero n := ⟨hn.ne'⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime δ hco
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (δ : ZMod n) := ZMod.coe_unitOfCoprime δ hco
  refine ⟨((c - x) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
  ring
