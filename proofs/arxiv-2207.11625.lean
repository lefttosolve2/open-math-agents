import OMAStatements.S_arxiv_2207_11625

open scoped ENNReal
open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  refine ⟨fun δ hδ0 hδ1 => ?_, fun h => ?_⟩
  · have hc : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ne_top_of_lt hδ1)
    have hc0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 (ne_top_of_lt hδ1)).ne'
    unfold OMA.S_arxiv_2207_11625.cutoffCost
    have key : OuterMeasure.boundedBy
        (fun U : Set (EuclideanSpace ℝ (Fin n)) => if ediam U < δ then ediam U ^ t else ∞) ≤
        OuterMeasure.boundedBy (δ ^ (t - s) • fun U : Set (EuclideanSpace ℝ (Fin n)) =>
          if ediam U < δ then ediam U ^ s else ∞) := by
      rw [OuterMeasure.le_boundedBy]
      intro U
      refine (OuterMeasure.boundedBy_le U).trans ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs with hU
      · by_cases hd : ediam U = 0
        · rw [hd, ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le
        · have hdt : ediam U ≠ ∞ := ne_top_of_lt hU
          have : ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
            rw [← ENNReal.rpow_add _ _ hd hdt]; congr 1; ring
          rw [this]
          gcongr
      · rw [ENNReal.mul_top hc0]
    have := key A
    rw [← OuterMeasure.smul_boundedBy hc] at this
    simpa using this
  · rcases Measure.hausdorffMeasure_zero_or_top hst A with h' | h'
    · exact h'
    · exact absurd h' h
