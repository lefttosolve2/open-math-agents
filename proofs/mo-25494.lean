import OMAStatements.S_mo_25494

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdu x) hf.neg
  rw [ha, hb, sub_zero, intervalIntegral.integral_neg] at h
  linarith
