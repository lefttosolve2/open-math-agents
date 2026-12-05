import OMAStatements.S_mo_360529

open MeasureTheory Set
open scoped FourierTransform

namespace OMAProof

lemma piece_eq (a b w : ℝ) (c : ℂ) :
    (∫ v : ℝ, (𝐞 (-(v * w)) : ℂ) • (Ioc a b).indicator (fun _ => c) v)
      = ∫ v in Ioc a b, (𝐞 (-(v * w)) : ℂ) • c := by
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  funext v
  by_cases hv : v ∈ Ioc a b <;> simp [hv]

lemma piece_bound1 (a b w : ℝ) (c : ℂ) :
    ‖∫ v in Ioc a b, (𝐞 (-(v * w)) : ℂ) • c‖ ≤ ‖c‖ * |b - a| := by
  calc ‖∫ v in Ioc a b, (𝐞 (-(v * w)) : ℂ) • c‖
      ≤ ‖c‖ * (volume (Ioc a b)).toReal := by
        apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
        intro v _
        simp [Circle.norm_coe]
    _ ≤ ‖c‖ * |b - a| := by
        have : (ENNReal.ofReal (b-a)).toReal ≤ |b-a| := by
          rcases le_total 0 (b-a) with h|h
          · rw [ENNReal.toReal_ofReal h]; exact le_abs_self _
          · rw [ENNReal.ofReal_of_nonpos h]; simp
        rw [Real.volume_Ioc]
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

lemma piece_bound2 (a b w : ℝ) (c : ℂ) (hw : w ≠ 0) :
    ‖∫ v in Ioc a b, (𝐞 (-(v * w)) : ℂ) • c‖ ≤ ‖c‖ / |w| := by
  rcases le_or_gt a b with hab | hab
  · rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_smul_const]
    have hC : ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast (by have := Real.pi_pos; positivity : (-2 * Real.pi * w : ℝ) ≠ 0)
    have h1 : ∀ v : ℝ, (𝐞 (-(v * w)) : ℂ)
        = Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * v) := by
      intro v
      rw [Real.fourierChar_apply]
      congr 1
      push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hC, norm_smul, norm_div]
    have e1 : ∀ x : ℝ, ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * x)‖ = 1 := by
      intro x
      have : (((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * x = ((-2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hn : ‖((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi * |w| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      simp [abs_of_pos Real.pi_pos]
    rw [hn]
    have hsub := norm_sub_le (Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * b))
      (Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * a))
    rw [e1, e1] at hsub
    have hwpos : 0 < |w| := abs_pos.mpr hw
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have key : ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * b)
        - Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * a)‖ / (2 * Real.pi * |w|)
        ≤ 1 / |w| := by
      rw [div_le_div_iff₀ (by positivity) hwpos]; nlinarith
    calc _ ≤ (1 / |w|) * ‖c‖ := mul_le_mul_of_nonneg_right key (norm_nonneg _)
      _ = _ := by ring
  · rw [Ioc_eq_empty (not_lt.mpr hab.le)]
    simp
    positivity

lemma piece_total (a b w : ℝ) (c : ℂ) :
    ‖∫ v : ℝ, (𝐞 (-(v * w)) : ℂ) • (Ioc a b).indicator (fun _ => c) v‖
      ≤ (2 * ‖c‖ * (|b - a| + 1)) * ‖(1 + ‖w‖) ^ (-1 : ℝ)‖ := by
  rw [piece_eq]
  have hpos : 0 < 1 + ‖w‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _), Real.rpow_neg_one,
    ← div_eq_mul_inv, Real.norm_eq_abs]
  have hc := norm_nonneg c
  have hba := abs_nonneg (b - a)
  rcases le_or_gt |w| 1 with hw | hw
  · refine (piece_bound1 a b w c).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg w, mul_nonneg (mul_nonneg hc hba) (sub_nonneg.2 hw)]
  · refine (piece_bound2 a b w c (by intro h; simp [h] at hw; linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg hc (sub_nonneg.2 hw.le), mul_nonneg (mul_nonneg hc hba) (abs_nonneg w)]

lemma piece_integrable (a b w : ℝ) (c : ℂ) :
    Integrable (fun v : ℝ => (𝐞 (-(v * w)) : ℂ) • (Ioc a b).indicator (fun _ => c) v) := by
  have : (fun v : ℝ => (𝐞 (-(v * w)) : ℂ) • (Ioc a b).indicator (fun _ => c) v)
      = (Ioc a b).indicator (fun v => (𝐞 (-(v * w)) : ℂ) • c) := by
    funext v; by_cases hv : v ∈ Ioc a b <;> simp [hv]
  rw [this]
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply Continuous.integrableOn_Ioc
  fun_prop

lemma g_memLp (p : ℝ) (hp : 1 < p) :
    MemLp (fun w : ℝ => (1 + ‖w‖) ^ (-1 : ℝ)) (ENNReal.ofReal p) := by
  have hcont : Continuous (fun w : ℝ => (1 + ‖w‖) ^ (-1 : ℝ)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro x; left; positivity
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (by simp; linarith) (by simp)]
  have h : (fun x : ℝ => ‖(1 + ‖x‖) ^ (-1 : ℝ)‖ ^ (ENNReal.ofReal p).toReal)
      = fun x : ℝ => (1 + ‖x‖) ^ (-p) := by
    funext x
    have hpos : 0 < 1 + ‖x‖ := by positivity
    rw [ENNReal.toReal_ofReal (by linarith), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_mul hpos.le]
    congr 1; ring
  rw [h]
  apply integrable_one_add_norm
  simp [hp]

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  have hfe : f = fun x => ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x := funext hf
  have hint : Integrable f := by
    rw [hfe]
    apply integrable_finsetSum
    intro i _
    exact (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hint
  refine (OMAProof.g_memLp p hp).of_le_mul (c := ∑ i ∈ s, 2 * ‖c i‖ * (|b i - a i| + 1))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.fourier_real_eq, hfe]
  simp_rw [Circle.smul_def, Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => OMAProof.piece_integrable _ _ _ _), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => OMAProof.piece_total _ _ _ _)
