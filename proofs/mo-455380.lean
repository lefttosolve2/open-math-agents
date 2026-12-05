import OMAStatements.S_mo_455380

open Filter OMA.S_mo_455380
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  set h : ℝ → ℝ := expNegInvGlue with hh
  have hc : ContDiff ℝ ∞ h := expNegInvGlue.contDiff
  have hneg : ContDiff ℝ ∞ (fun x : ℝ => h (-x)) := hc.comp contDiff_neg
  have h0 : h 0 = 0 := expNegInvGlue.zero_of_nonpos le_rfl
  refine ⟨fun x => ((h x + h (-x) : ℝ) : ℂ), fun x => ((h x - h (-x) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (hc.add hneg)
  · exact Complex.ofRealCLM.contDiff.comp (hc.sub hneg)
  · simp [h0]
  · simp [h0]
  · funext x
    apply Quotient.sound
    show _ = _ ∨ _ = -_
    simp only [Function.comp]
    rcases le_or_gt 0 x with hx | hx
    · have : h (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      left; simp [this]
    · have : h x = 0 := expNegInvGlue.zero_of_nonpos hx.le
      right; simp [this]
  · rintro (H | H)
    · obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 H
      have hp : 0 < h (ε/2) := expNegInvGlue.pos_of_pos (by linarith)
      have := H (y := -(ε/2)) (by simp [Real.dist_eq, abs_of_pos hε]; linarith)
      have h1 : h (-(ε/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [h1] at this
      have := Complex.ofReal_injective (by simpa using this : ((h (ε/2) : ℝ) : ℂ) = ((-h (ε/2) : ℝ) : ℂ))
      linarith
    · obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 H
      have hp : 0 < h (ε/2) := expNegInvGlue.pos_of_pos (by linarith)
      have := H (y := ε/2) (by simp [Real.dist_eq, abs_of_pos hε]; linarith)
      have h1 : h (-(ε/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [h1] at this
      have := Complex.ofReal_injective (by simpa using this : ((h (ε/2) : ℝ) : ℂ) = ((-h (ε/2) : ℝ) : ℂ))
      linarith
