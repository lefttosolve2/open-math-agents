import OMAStatements.S_arxiv_2207_11625

open scoped ENNReal
open MeasureTheory Metric
open OMA.S_arxiv_2207_11625 (cutoffCost)

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  constructor
  · intro δ hδ hδone
    have hgap : 0 ≤ t - s := sub_nonneg.mpr hst.le
    have hδtop : δ ≠ ∞ := ne_top_of_lt (hδone.trans ENNReal.one_lt_top)
    have hfactor0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos_of_nonneg hδ hgap).ne'
    have hfactortop : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hgap hδtop
    have hscaled : (δ ^ (t - s))⁻¹ • cutoffCost (n := n) t δ ≤ cutoffCost s δ := by
      apply OuterMeasure.le_boundedBy.mpr
      intro U
      change (δ ^ (t - s))⁻¹ * cutoffCost t δ U ≤
        (if ediam U < δ then ediam U ^ s else ∞)
      by_cases hU : ediam U < δ
      · rw [if_pos hU, ENNReal.inv_mul_le_iff hfactor0 hfactortop]
        have hcost : cutoffCost t δ U ≤ ediam U ^ t := by
          unfold cutoffCost
          exact (OuterMeasure.boundedBy_le U).trans_eq (if_pos hU)
        refine hcost.trans ?_
        calc
          ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
            rw [← ENNReal.rpow_add_of_nonneg (t - s) s hgap hs, sub_add_cancel]
          _ ≤ _ := mul_left_mono (ENNReal.rpow_le_rpow hU.le hgap)
      · rw [if_neg hU]
        exact le_top
    exact (ENNReal.inv_mul_le_iff hfactor0 hfactortop).mp (hscaled A)
  · intro hA
    exact (Measure.hausdorffMeasure_zero_or_top hst A).resolve_right hA
