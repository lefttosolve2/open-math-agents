import OMAStatements.S_arxiv_2610_35319

namespace D7Cascade

theorem whole : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hSyl
  have he := congrArg (fun T : E →L[ℝ] F => T (u t)) hSyl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at he
  have hc : C (u t) + (Sdot (u t) + S t (A (u t))) = D (S t (u t)) := by
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    abel
  have hd := hv.add (hS.clm_apply hu)
  apply hd.congr_deriv
  simp only [map_add]
  calc
    D (v t) + C (u t) + (Sdot (u t) + (S t (A (u t)) + S t force)) =
        D (v t) + (C (u t) + (Sdot (u t) + S t (A (u t)))) + S t force := by abel
    _ = D (v t) + D (S t (u t)) + S t force := by rw [hc]

end D7Cascade

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := D7Cascade.whole
