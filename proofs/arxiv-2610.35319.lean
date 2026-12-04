import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hRicc
  have hSu : HasDerivAt (fun s => S s (u s)) (Sdot (u t) + S t (A (u t) + force)) t :=
    hS.clm_apply hu
  have hsum : HasDerivAt (fun s => v s + S s (u s))
      ((D (v t) + C (u t)) + (Sdot (u t) + S t (A (u t) + force))) t :=
    hv.add hSu
  have hR := congrArg (fun (L : E →L[ℝ] F) => L (u t)) hRicc
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at hR
  have hder : (D (v t) + C (u t)) + (Sdot (u t) + S t (A (u t) + force)) =
      D (v t + S t (u t)) + S t force := by
    rw [map_add (S t), map_add D]
    have hC : C (u t) + Sdot (u t) + S t (A (u t)) = D (S t (u t)) := by
      have := eq_add_of_sub_eq hR
      rw [← add_eq_zero_iff_eq_neg] at hR
      calc
        C (u t) + Sdot (u t) + S t (A (u t))
            = (Sdot (u t) + S t (A (u t)) - D (S t (u t)) + C (u t)) + D (S t (u t)) := by abel
        _ = 0 + D (S t (u t)) := by rw [hR]
        _ = D (S t (u t)) := zero_add _
    calc
      (D (v t) + C (u t)) + (Sdot (u t) + (S t (A (u t)) + S t force))
          = D (v t) + (C (u t) + Sdot (u t) + S t (A (u t))) + S t force := by abel
      _ = D (v t) + D (S t (u t)) + S t force := by rw [hC]
  rw [hder] at hsum
  exact hsum
