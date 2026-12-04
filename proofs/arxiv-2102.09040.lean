import OMAStatements.S_arxiv_2102_09040

open unitInterval OMA.S_arxiv_2102_09040

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz hclosed
  have hprojection (t : I) :
      (↑(liftedAngle γ z hz t) : AddCircle (2 * Real.pi)) = direction γ z hz t := by
    exact congrFun ((AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
      (direction γ z hz) (γ 0 - z).arg rfl) t
  have hclosedDirection : direction γ z hz 1 = direction γ z hz 0 := by
    change ((γ 1 - z).arg : Real.Angle) = ((γ 0 - z).arg : Real.Angle)
    rw [hclosed]
  have hzero : (↑(windingAngle γ z hz) : AddCircle (2 * Real.pi)) = 0 := by
    rw [windingAngle, AddCircle.coe_sub]
    exact sub_eq_zero.mpr ((hprojection 1).trans (hclosedDirection.trans (hprojection 0).symm))
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hzero
  rw [zsmul_eq_mul, mul_comm (k : ℝ)] at hk
  exact ⟨k, hk.symm⟩
