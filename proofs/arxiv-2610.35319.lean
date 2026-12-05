import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hric
  have h1 := hS.clm_apply hu
  have h2 := hv.add h1
  refine h2.congr_deriv ?_
  have hx := congrArg (fun L : E →L[ℝ] F => L (u t)) hric
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at hx
  have : Sdot (u t) = -C (u t) - S t (A (u t)) + D (S t (u t)) := by
    rw [← hx]; abel
  rw [this]
  simp only [map_add]
  abel
