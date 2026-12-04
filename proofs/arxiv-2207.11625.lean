import OMAStatements.S_arxiv_2207_11625

open OMA.S_arxiv_2207_11625 MeasureTheory Metric
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  constructor
  · intro δ hδ hδ1
    let c := δ^(t-s)
    have hpow : 0 ≤ t-s := sub_nonneg.mpr hst.le
    have hc₀ : c ≠ 0 := (ENNReal.rpow_pos_of_nonneg hδ hpow).ne'
    have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpow (ne_top_of_lt hδ1)
    change cutoffCost t δ A ≤ c * cutoffCost s δ A
    suffices he : cutoffCost t δ ≤ c • cutoffCost s δ by exact he A
    unfold cutoffCost
    rw [OuterMeasure.smul_boundedBy hc, OuterMeasure.le_boundedBy]
    intro U
    apply (OuterMeasure.boundedBy_le U).trans
    change (if ediam U < δ then ediam U^t else ∞) ≤
      c * (if ediam U < δ then ediam U^s else ∞)
    by_cases hu : ediam U < δ
    · rw [if_pos hu, if_pos hu, ← sub_add_cancel t s, ENNReal.rpow_add_of_nonneg _ _ hpow hs]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hu.le hpow) (zero_le : 0 ≤ ediam U ^ s)
    · rw [if_neg hu, if_neg hu, ENNReal.mul_top hc₀]
  · intro h
    exact (Measure.hausdorffMeasure_zero_or_top hst A).resolve_right h
