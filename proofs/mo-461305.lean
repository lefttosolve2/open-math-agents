import OMAStatements.S_mo_461305
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal Topology

lemma OMA.cf_formula {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (OMA.S_mo_461305.mixture w v) t
      = ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : ℝ => cexp (t * x * I))
        (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
    intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, OMA.S_mo_461305.mixture, integral_finsetSum_measure hint]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal,
    ENNReal.toReal_ofReal (hw i)]
  simp only [ofReal_zero, mul_zero, zero_mul, zero_sub, real_smul]

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  have hv' : ∀ i, (0 : ℝ) < v i := fun i => NNReal.coe_pos.mpr (hv i)
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [OMA.cf_formula w v hw]
    exact ofReal_im _
  · intro s hs t ht hst
    simp only [OMA.cf_formula w v hw, ofReal_re]
    have hs0 : (0 : ℝ) < s := hs
    have hsq : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs0.le two_ne_zero
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw i)
      rw [h0] at hsum
      exact zero_ne_one hsum
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hsq.le (hv' i).le
      linarith
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      apply mul_lt_mul_of_pos_left _ hj
      apply Real.exp_lt_exp.mpr
      have := mul_lt_mul_of_pos_left hsq (hv' j)
      linarith
  · have hfun : charFun (OMA.S_mo_461305.mixture w v)
        = fun t => ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) :=
      funext (OMA.cf_formula w v hw)
    rw [hfun, ← ofReal_zero]
    apply (continuous_ofReal.tendsto 0).comp
    have h0 : (0 : ℝ) = ∑ i : Fin n, w i * 0 := by simp
    rw [h0]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_neg_atTop_atBot.comp
    apply Tendsto.atTop_div_const (by norm_num)
    exact Tendsto.const_mul_atTop (hv' i) (tendsto_pow_atTop two_ne_zero)
