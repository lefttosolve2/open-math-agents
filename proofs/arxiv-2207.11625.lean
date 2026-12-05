import OMAStatements.S_arxiv_2207_11625
import Mathlib

open scoped ENNReal
open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs0 hst
  refine ⟨?_, fun hfin => (Measure.hausdorffMeasure_zero_or_top hst A).resolve_right hfin⟩
  intro δ hδpos hδlt
  have hδtop : δ ≠ ∞ := (hδlt.trans ENNReal.one_lt_top).ne
  have hts : 0 ≤ t - s := sub_nonneg.2 hst.le
  have hctop : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hts hδtop
  have hc0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδpos hδtop).ne'
  -- pointwise comparison of the two cost functions
  have hpt : ∀ U : Set (EuclideanSpace ℝ (Fin n)),
      (if ediam U < δ then ediam U ^ t else ∞) ≤
        δ ^ (t - s) * (if ediam U < δ then ediam U ^ s else ∞) := by
    intro U
    by_cases h : ediam U < δ
    · rw [if_pos h, if_pos h]
      have hsplit : ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hts hs0, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow h.le hts) _
    · rw [if_neg h, if_neg h, ENNReal.mul_top hc0]
  -- comparison of the outer measures
  have hle : OuterMeasure.boundedBy
        (fun U : Set (EuclideanSpace ℝ (Fin n)) => if ediam U < δ then ediam U ^ t else ∞) ≤
      δ ^ (t - s) • OuterMeasure.boundedBy
        (fun U : Set (EuclideanSpace ℝ (Fin n)) => if ediam U < δ then ediam U ^ s else ∞) := by
    rw [OuterMeasure.smul_boundedBy hctop, OuterMeasure.le_boundedBy]
    intro U
    exact (OuterMeasure.boundedBy_le U).trans (hpt U)
  exact hle A
