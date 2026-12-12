import OMAStatements.S_mo_136735
import Mathlib.Tactic.Positivity

open MeasureTheory Set Real

theorem OMA.solution : type_of% @OMA.S_mo_136735.main := by
  intro X _ _ S B M hM bound v w comm meas α s ha hb hs
  have cmp (U : Set ℝ) (hU : MeasurableSet U) (pos : U ⊆ Ioi 0)
      (b C : ℝ) (hC : 0 ≤ C)
      (h : ∀ t ∈ U, t^(1-α)*‖B t v‖ ≤ t^b*C)
      (p : IntegrableOn (fun t : ℝ => t^(b*s-1)) U) :
      IntegrableOn (fun t : ℝ => (t^(1-α)*‖B t v‖)^s/t) U := by
    refine Integrable.mono' (p.mul_const (C^s)) (Measurable.aestronglyMeasurable ?_) ?_
    · exact (((measurable_id'.pow_const _).mul meas).pow_const _).div measurable_id'
    · filter_upwards [ae_restrict_mem hU] with t ht
      have ht' : 0 < t := pos ht
      simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (t^(1-α)*‖B t v‖)^s/t)]
      calc
        _ ≤ (t^b*C)^s/t := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (h t ht) hs.le) ht'.le
        _ = _ := by
          rw [Real.mul_rpow (by positivity) hC,← Real.rpow_mul ht'.le,
            Real.rpow_sub_one ht'.ne',div_mul_eq_mul_div]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · refine cmp _ measurableSet_Ioc (fun _ ht => ht.1) (1-α) (M*‖w‖) (by positivity) ?_ ?_
    · intro t ht
      have hp := ht.1
      rw [comm t hp]
      exact mul_le_mul_of_nonneg_left ((S t).le_of_opNorm_le (bound t hp).1 w)
        (Real.rpow_nonneg hp.le _)
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness),
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      nlinarith
  · refine cmp _ measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) (-α) (M*‖v‖) (by positivity) ?_ ?_
    · intro t ht
      have hp : 0 < t := lt_trans zero_lt_one ht
      rw [show 1-α = -α+1 by ring,Real.rpow_add_one hp.ne',mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp.le _)
      calc
        _ ≤ t*(‖B t‖*‖v‖) := mul_le_mul_of_nonneg_left ((B t).le_opNorm v) hp.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (bound t hp).2 (norm_nonneg _)
    · exact integrableOn_Ioi_rpow_of_lt (by nlinarith) zero_lt_one
