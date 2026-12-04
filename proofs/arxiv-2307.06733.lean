import OMAStatements.S_arxiv_2307_06733
import Mathlib

/-!
For α ≥ 0 the optimal value for the objective (1 + α) • c is (1 + α) times the nominal optimum
(attained at x). Every objective d in the box satisfies d ≤ (1 + α) • c termwise, so on the
nonnegative feasible set its optimal value is at most that of (1 + α) • c, which lies in the box:
the worst value is attained there. The derivative of α ↦ (1 + α) * K at 0 is K.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hopt
  have ha : ∀ α : ℝ, 0 ≤ α → OMA.S_arxiv_2307_06733.optimalValue A b ((1 + α) • c) =
      (((1 + α) * dotProduct c x : ℝ) : EReal) := by
    intro α hα
    apply IsLeast.csInf_eq
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · simp only [smul_dotProduct, smul_eq_mul]
    · rintro z ⟨y, hy, rfl⟩
      simp only [smul_dotProduct, smul_eq_mul]
      exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hopt y hy) (by linarith))
  have hb : ∀ α : ℝ, 0 ≤ α → OMA.S_arxiv_2307_06733.worstValue A b c α =
      OMA.S_arxiv_2307_06733.optimalValue A b ((1 + α) • c) := by
    intro α hα
    apply IsGreatest.csSup_eq
    refine ⟨⟨(1 + α) • c, ?_, rfl⟩, ?_⟩
    · intro i
      have h := mul_nonneg hα (hc i)
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith
    · rintro z ⟨d, hd, rfl⟩
      apply le_sInf
      rintro z ⟨y, hy, rfl⟩
      apply le_trans (sInf_le (Set.mem_image_of_mem _ hy))
      apply EReal.coe_le_coe_iff.mpr
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (hy.2 i)
      linarith [(hd i).2]
  refine ⟨fun α hα => ⟨hb α hα, (hb α hα).trans (ha α hα)⟩, ?_⟩
  have hd : HasDerivAt (fun α : ℝ => (1 + α) * dotProduct c x) (dotProduct c x) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (dotProduct c x)
    rw [one_mul] at this
    exact this
  apply hd.hasDerivWithinAt.congr
  · intro α hα
    show (OMA.S_arxiv_2307_06733.worstValue A b c α).toReal = (1 + α) * dotProduct c x
    rw [hb α hα, ha α hα, EReal.toReal_coe]
  · show (OMA.S_arxiv_2307_06733.worstValue A b c 0).toReal = (1 + 0) * dotProduct c x
    rw [hb 0 le_rfl, ha 0 le_rfl, EReal.toReal_coe]
