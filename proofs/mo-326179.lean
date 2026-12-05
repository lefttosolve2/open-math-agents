import OMAStatements.S_mo_326179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326179.main := by
  intro K _ L _ _ S _ _ D η hD hη hc t X Y
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [hD X Y, hη X Y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_smul]
  rw [hc X Y]
  abel
