import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hrel
  have h := hv.add (hS.clm_apply hu)
  refine h.congr_deriv ?_
  have e := congrArg (fun T : E →L[ℝ] F => T (u t)) hrel
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.neg_apply] at e
  rw [map_add, map_add]
  have e2 : Sdot (u t) = -C (u t) - (S t) (A (u t)) + D ((S t) (u t)) := by
    rw [← e]; abel
  rw [e2]
  abel
