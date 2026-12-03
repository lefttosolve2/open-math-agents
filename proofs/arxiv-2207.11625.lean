import OMAStatements.S_arxiv_2207_11625
import Mathlib
open scoped ENNReal
open MeasureTheory Metric
open OMA.S_arxiv_2207_11625
 theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  constructor
  · intro δ hδ hδ1
    unfold cutoffCost OuterMeasure.boundedBy
    unfold OuterMeasure.ofFunction
    change (⨅ f : ℕ → Set (EuclideanSpace ℝ (Fin n)), ⨅ (_ : A ⊆ ⋃ i, f i), ∑' i, ⨆ (_ : (f i).Nonempty), if ediam (f i) < δ then ediam (f i) ^ t else ∞) ≤ δ ^ (t - s) * (⨅ f : ℕ → Set (EuclideanSpace ℝ (Fin n)), ⨅ (_ : A ⊆ ⋃ i, f i), ∑' i, ⨆ (_ : (f i).Nonempty), if ediam (f i) < δ then ediam (f i) ^ s else ∞)
    have hc0 : δ ^ (t - s) ≠ 0 := by positivity

    have hdT : δ ≠ ∞ := ne_top_of_lt (lt_trans hδ1 ENNReal.one_lt_top)
    have hcT : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hdT
    rw [ENNReal.mul_iInf (fun h => (hcT h).elim)]
    apply iInf_mono
    intro f
    by_cases hf : A ⊆ ⋃ i, f i
    · simp only [iInf_pos hf]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases hi : (f i).Nonempty
      · simp only [iSup_pos hi]
        by_cases hd : ediam (f i) < δ
        · simp only [if_pos hd]
          calc
            ediam (f i) ^ t = ediam (f i) ^ (t - s) * ediam (f i) ^ s := by
              rw [← ENNReal.rpow_add_of_nonneg (t - s) s (by linarith : 0 ≤ t - s) hs]; congr 1; ring
            _ ≤ δ ^ (t - s) * ediam (f i) ^ s := by
              exact mul_le_mul (ENNReal.rpow_le_rpow hd.le (by linarith)) le_rfl zero_le zero_le
        · simp [hd, hc0]
      · simp [hi]
    · simp [hf, hc0]
  · exact fun h => (Measure.hausdorffMeasure_zero_or_top hst A).resolve_right h
