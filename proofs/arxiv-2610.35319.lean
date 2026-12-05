import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hs heq
  have h := hv.add (hs.clm_apply hu)
  convert h using 1
  · rfl
  · have hk := congrArg (fun L : E →L[ℝ] F => L (u t)) heq
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at hk
    try simp only [map_add]
    have hk2 : D (S t (u t)) = Sdot (u t) + S t (A (u t)) + C (u t) := by
      have ht := congrArg (fun z : F => z + D (S t (u t)) + C (u t)) hk
      abel_nf at ht ⊢
      exact ht.symm
    rw [hk2]
    abel