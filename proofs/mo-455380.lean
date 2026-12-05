import OMAStatements.S_mo_455380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  have hc2 : ∀ n : ℕ∞, ContDiff ℝ n (fun x : ℝ => expNegInvGlue (-x)) :=
    fun n => expNegInvGlue.contDiff.comp contDiff_neg
  refine ⟨fun x => ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ),
    fun x => ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.add (hc2 _))
  · exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.sub (hc2 _))
  · simp [expNegInvGlue.zero]
  · simp [expNegInvGlue.zero]
  · funext x
    show Quotient.mk OMA.S_mo_455380.halfTurn _ = Quotient.mk OMA.S_mo_455380.halfTurn _
    apply Quotient.sound
    show ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ) =
        ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ) ∨
      ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ) =
        -((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ)
    rcases le_total 0 x with hx | hx
    · left
      have h0 : expNegInvGlue (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [h0]
    · right
      have h0 : expNegInvGlue x = 0 := expNegInvGlue.zero_of_nonpos hx
      simp [h0]
  · rintro (h | h)
    · have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Iio 0), x < 0 := self_mem_nhdsWithin
      obtain ⟨x, hx, hfx⟩ := (h1.and (h.filter_mono nhdsWithin_le_nhds)).exists
      have hpos := expNegInvGlue.pos_of_pos (show 0 < -x by linarith)
      have hfx' : ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ) =
          ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ) := hfx
      have h2 := Complex.ofReal_injective hfx'
      linarith
    · have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
      obtain ⟨x, hx, hfx⟩ := (h1.and (h.filter_mono nhdsWithin_le_nhds)).exists
      have hpos := expNegInvGlue.pos_of_pos hx
      have hfx' : ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ) =
          ((-(expNegInvGlue x - expNegInvGlue (-x)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_neg]
        exact hfx
      have h2 := Complex.ofReal_injective hfx'
      linarith
