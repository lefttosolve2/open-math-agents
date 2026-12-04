import OMAStatements.S_arxiv_2102_09040

-- Problem: arxiv-2102.09040
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz h01
  have hl := (AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
    (OMA.S_arxiv_2102_09040.direction γ z hz) ((γ 0 - z).arg) rfl
  have h1 := congrFun hl 1
  have h0 := congrFun hl 0
  have hd : OMA.S_arxiv_2102_09040.direction γ z hz 1 = OMA.S_arxiv_2102_09040.direction γ z hz 0 := by
    show ((γ 1 - z).arg : Real.Angle) = ((γ 0 - z).arg : Real.Angle)
    rw [h01]
  have h2 : ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 1 : ℝ) : Real.Angle) = ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 0 : ℝ) : Real.Angle) := by
    have a1 : ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 1 : ℝ) : Real.Angle) = OMA.S_arxiv_2102_09040.direction γ z hz 1 := h1
    have a0 : ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 0 : ℝ) : Real.Angle) = OMA.S_arxiv_2102_09040.direction γ z hz 0 := h0
    rw [a1, a0, hd]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  exact ⟨k, hk⟩
