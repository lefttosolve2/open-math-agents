import OMAStatements.S_arxiv_2102_09040

open unitInterval OMA.S_arxiv_2102_09040 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz hclose
  let θ := liftedAngle γ z hz
  have hlift (t : I) : (θ t : Real.Angle) = direction γ z hz t :=
    congrFun ((AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
      (direction γ z hz) (γ 0 - z).arg rfl) t
  have hend : (θ 1 : Real.Angle) = (θ 0 : Real.Angle) := by
    rw [hlift 1, hlift 0]
    change (((γ 1 - z).arg : ℝ) : Real.Angle) = (((γ 0 - z).arg : ℝ) : Real.Angle)
    rw [hclose]
  have hzero : ((θ 1 - θ 0 : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, hend, sub_self]
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
  exact ⟨k, by simpa [windingAngle, θ, zsmul_eq_mul, mul_comm] using hk.symm⟩
