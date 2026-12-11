import OMAStatements.S_mse_1260928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1260928.main := by
  intro p hp
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  refine ⟨(a.val : ℤ), (b.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hab]
  ring
