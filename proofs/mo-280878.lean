import OMAStatements.S_mo_280878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  have hih : i h = h⁻¹ := by
    have := congrArg Inv.inv hh
    simpa using this.symm
  refine ⟨i.trans (MulAut.conj h⁻¹), fun g => ?_, fun g => ?_⟩
  · simp [MulAut.conj_apply]
  · simp [MulAut.conj_apply, map_mul, map_inv, hi, hih, mul_assoc]
