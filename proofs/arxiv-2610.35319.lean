import OMAStatements.S_arxiv_2610_35319

namespace OMA.P_arxiv_2610_35319

open OMA.S_arxiv_2610_35319

theorem solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hSyl
  have hSu := hS.clm_apply hu
  have hsum := hv.add hSu
  refine hsum.congr_deriv ?_
  have hSyl_u : (Sdot + (S t).comp A - D.comp (S t)) (u t) = (-C) (u t) :=
    congrArg (fun L : E →L[ℝ] F => L (u t)) hSyl
  simp only [ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_comp',
    ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, Pi.sub_apply,
    Function.comp_apply, map_add] at hSyl_u ⊢
  have h1 : Sdot (u t) = D (S t (u t)) - S t (A (u t)) - C (u t) := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    have := congrArg (fun x => x + D (S t (u t)) + C (u t)) hSyl_u
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  rw [h1]
  abel

end OMA.P_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main :=
  OMA.P_arxiv_2610_35319.solution
