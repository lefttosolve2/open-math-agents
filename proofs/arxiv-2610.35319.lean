import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hSylvester
  have hpoint := congrArg (fun T : E →L[ℝ] F => T (u t)) hSylvester
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply] at hpoint
  have hcancel : C (u t) + (Sdot (u t) + S t (A (u t))) = D (S t (u t)) := by
    calc
      _ = (Sdot (u t) + S t (A (u t)) - D (S t (u t))) +
          C (u t) + D (S t (u t)) := by abel
      _ = _ := by rw [hpoint, neg_add_cancel, zero_add]
  have hvalue : (D (v t) + C (u t)) + (Sdot (u t) + S t (A (u t) + force)) =
      D (v t + S t (u t)) + S t force := by
    simp only [map_add]
    calc
      _ = D (v t) + (C (u t) + (Sdot (u t) + S t (A (u t)))) + S t force := by abel
      _ = _ := by rw [hcancel]
  rw [← hvalue]
  exact hv.add (hS.clm_apply hu)
