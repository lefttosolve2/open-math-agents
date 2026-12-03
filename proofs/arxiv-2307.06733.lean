import OMAStatements.S_arxiv_2307_06733
import Mathlib

open OMA.S_arxiv_2307_06733 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hopt
  have hopt' : ∀ α ≥ (0 : ℝ), optimalValue A b ((1 + α) • c) =
      (((1 + α) * dotProduct c x : ℝ) : EReal) := by
    intro α hα
    unfold optimalValue
    apply IsLeast.csInf_eq
    refine ⟨⟨x, hx, by simp only [smul_dotProduct, smul_eq_mul]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [smul_dotProduct, smul_eq_mul]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (hopt y hy) (by linarith))
  have hworst : ∀ α ≥ (0 : ℝ), worstValue A b c α = optimalValue A b ((1 + α) • c) := by
    intro α hα
    unfold worstValue
    apply IsGreatest.csSup_eq
    refine ⟨⟨(1 + α) • c, fun i => ?_, rfl⟩, ?_⟩
    · have := hc i
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    · rintro _ ⟨d, hd, rfl⟩
      rw [hopt' α hα]
      calc optimalValue A b d ≤ ((dotProduct d x : ℝ) : EReal) :=
            sInf_le ⟨x, hx, rfl⟩
        _ ≤ (((1 + α) * dotProduct c x : ℝ) : EReal) := by
            apply EReal.coe_le_coe_iff.2
            rw [← smul_eq_mul, ← smul_dotProduct]
            exact dotProduct_le_dotProduct_of_nonneg_right
              (fun i => by have := (hd i).2; simp only [Pi.smul_apply, smul_eq_mul]; linarith)
              hx.2
  refine ⟨fun α hα => ⟨hworst α hα, by rw [hworst α hα, hopt' α hα]⟩, ?_⟩
  have hlin : HasDerivWithinAt (fun α : ℝ => (1 + α) * dotProduct c x) (dotProduct c x)
      (Set.Ici 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (dotProduct c x)
    simpa using this.hasDerivWithinAt
  refine hlin.congr (fun α hα => ?_) ?_
  · rw [hworst α hα, hopt' α hα, EReal.toReal_coe]
  · rw [hworst 0 le_rfl, hopt' 0 le_rfl, EReal.toReal_coe]
