import OMAStatements.S_arxiv_2207_11625

open scoped ENNReal
open MeasureTheory Metric OMA.S_arxiv_2207_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  constructor
  · intro δ hδ0 hδ1
    have hts : 0 < t - s := sub_pos.mpr hst
    have hδne0 : δ ≠ 0 := hδ0.ne'
    have hδnetop : δ ≠ ∞ := (lt_trans hδ1 ENNReal.one_lt_top).ne
    have hc0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 hδnetop).ne'
    have hctop : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hts.le hδnetop
    have hle : (δ ^ (t - s))⁻¹ • cutoffCost (n := n) t δ ≤ cutoffCost (n := n) s δ := by
      unfold cutoffCost
      refine OuterMeasure.le_boundedBy'.mpr fun U _ => ?_
      change (δ ^ (t - s))⁻¹ * cutoffCost (n := n) t δ U ≤
        if ediam U < δ then ediam U ^ s else ∞
      have hU : cutoffCost (n := n) t δ U ≤ if ediam U < δ then ediam U ^ t else ∞ :=
        OuterMeasure.boundedBy_le U
      refine (mul_le_mul_of_nonneg_left hU (bot_le)).trans ?_
      rw [ENNReal.inv_mul_le_iff hc0 hctop]
      split_ifs with hlt
      · by_cases h0 : ediam U = 0
        · rw [h0, ENNReal.zero_rpow_of_pos (lt_of_le_of_lt hs hst)]
          exact bot_le
        · have hUtop : ediam U ≠ ∞ := (lt_trans hlt (lt_trans hδ1 ENNReal.one_lt_top)).ne
          have hrpow : ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
            rw [← ENNReal.rpow_add _ _ h0 hUtop, sub_add_cancel]
          rw [hrpow]
          exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hlt.le hts.le) bot_le
      · rw [ENNReal.mul_top hc0]
    have hA : (δ ^ (t - s))⁻¹ * cutoffCost t δ A ≤ cutoffCost s δ A := hle A
    exact (ENNReal.inv_mul_le_iff hc0 hctop).mp hA
  · intro hne
    rcases Measure.hausdorffMeasure_zero_or_top hst A with h0 | htop
    · exact h0
    · exact absurd htop hne
