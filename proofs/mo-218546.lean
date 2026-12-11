import OMAStatements.S_mo_218546
open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  rw [div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr fun h => by simp [(sub_eq_zero.mp h).symm] at hz)
  simp [mul_im, mul_re]
  rw [normSq_apply] at hz
  nlinarith
