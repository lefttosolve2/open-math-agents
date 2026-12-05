import OMAStatements.S_arxiv_2207_11625

-- Problem: arxiv-2207.11625
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  refine ⟨?_, ?_⟩
  · intro δ hδ0 hδ1
    have hδtop : δ ≠ ⊤ := ne_top_of_lt hδ1
    have hc : δ ^ (t - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hδtop
    have hc0 : δ ^ (t - s) ≠ 0 := by
      intro h
      rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hδ0.ne' h1
      · exact hδtop h1
    have hle : (OMA.S_arxiv_2207_11625.cutoffCost t δ : MeasureTheory.OuterMeasure (EuclideanSpace ℝ (Fin n))) ≤
        (δ ^ (t - s)) • OMA.S_arxiv_2207_11625.cutoffCost s δ := by
      unfold OMA.S_arxiv_2207_11625.cutoffCost
      rw [MeasureTheory.OuterMeasure.smul_boundedBy hc, MeasureTheory.OuterMeasure.le_boundedBy]
      intro U
      refine (MeasureTheory.OuterMeasure.boundedBy_le U).trans ?_
      show (if Metric.ediam U < δ then Metric.ediam U ^ t else ⊤) ≤
        δ ^ (t - s) * (if Metric.ediam U < δ then Metric.ediam U ^ s else ⊤)
      split_ifs with hU
      · by_cases h0 : Metric.ediam U = 0
        · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]
          exact zero_le
        · have hfin : Metric.ediam U ≠ ⊤ := ne_top_of_lt (hU.trans hδ1)
          have e : Metric.ediam U ^ t = Metric.ediam U ^ (t - s) * Metric.ediam U ^ s := by
            rw [← ENNReal.rpow_add _ _ h0 hfin]
            congr 1
            ring
          rw [e]
          exact mul_le_mul' (ENNReal.rpow_le_rpow hU.le (by linarith)) le_rfl
      · rw [ENNReal.mul_top hc0]
    have h2 := hle A
    simpa using h2
  · intro h
    rcases MeasureTheory.Measure.hausdorffMeasure_zero_or_top hst A with h1 | h1
    · exact h1
    · exact absurd h1 h
