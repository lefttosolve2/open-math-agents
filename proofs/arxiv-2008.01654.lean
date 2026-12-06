import OMAStatements.S_arxiv_2008_01654

open MeasureTheory Set OMA.S_arxiv_2008_01654

private lemma halfSpikeIntegral_eq (d : ℝ) :
    halfSpikeIntegral d = if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold halfSpikeIntegral
  by_cases hd : 0 < d
  · rw [if_pos hd]
    have hbeta : (∫ u in Ioo (0 : ℝ) d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) = Real.pi := by
      have hsc := Complex.betaIntegral_scaled (1 / 2 : ℂ) (1 / 2 : ℂ) hd
      have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (1 / 2 : ℂ)) (t := (1 / 2 : ℂ))
        (by norm_num) (by norm_num)
      have hhalf : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
      rw [hhalf, Complex.Gamma_one, one_mul] at hgam
      rw [hhalf, sub_self, Complex.cpow_zero, one_mul, ← hgam] at hsc
      have hG12 : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        have := Complex.Gamma_ofReal (1 / 2 : ℝ)
        rw [Real.Gamma_one_half_eq] at this
        simpa using this
      rw [hG12] at hsc
      have hre := congr_arg Complex.re hsc
      have hrhs : ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)).re = Real.pi := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le, Complex.ofReal_re]
      rw [hrhs] at hre
      rw [← hre]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm]
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        have hu' : u ∈ Ioc 0 d := by simpa [Set.uIoc_of_le hd.le] using hu
        by_cases hud : u = d
        · subst hud; simp [Complex.zero_cpow (show (2⁻¹ : ℂ) - 1 ≠ 0 by norm_num)]
        · have hu0 : 0 < u := hu'.1
          have hud' : 0 < d - u := by linarith [lt_of_le_of_ne hu'.2 hud]
          have h1 : ((u : ℂ) ^ ((1 / 2 : ℂ) - 1)) = ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow hu0.le]; congr 1; norm_num
          have h2 : (((d - u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) = (((d - u) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow hud'.le]; congr 1; norm_num
          simp only [Complex.reCLM_apply, Complex.ofReal_sub] at *
          rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      · have hconv := Complex.betaIntegral_convergent (u := (1 / 2 : ℂ)) (v := (1 / 2 : ℂ))
          (by norm_num) (by norm_num)
        have hcomp0 : IntervalIntegrable (fun u : ℝ =>
            ((d⁻¹ * u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - ((d⁻¹ * u : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1)) volume (0 / d⁻¹) (1 / d⁻¹) :=
          IntervalIntegrable.comp_mul_left hconv
        have hcomp : IntervalIntegrable (fun u : ℝ =>
            ((d⁻¹ * u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - ((d⁻¹ * u : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1)) volume 0 d := by
          simpa [zero_div, div_inv_eq_mul, one_mul] using hcomp0
        refine ⟨((hcomp.const_mul ((d : ℂ) ^ ((1 / 2 : ℂ) - 1) * (d : ℂ) ^ ((1 / 2 : ℂ) - 1))).1).congr_fun (fun u hu' => ?_) measurableSet_Ioc, ?_⟩
        swap
        · rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty
        by_cases hud : u = d
        · subst hud; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'), Complex.zero_cpow (show (2⁻¹ : ℂ) - 1 ≠ 0 by norm_num)]
        · have hu0 : 0 < u := hu'.1
          have hud' : 0 < d - u := by linarith [lt_of_le_of_ne hu'.2 hud]
          have hexp : (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ)) : ℂ) := by norm_num
          have h1' : ((d : ℂ) ^ ((1 / 2 : ℂ) - 1)) * (((d⁻¹ * u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) =
              (u : ℂ) ^ ((1 / 2 : ℂ) - 1) := by
            rw [hexp, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hd.le, ← Complex.ofReal_cpow (by positivity),
              ← Complex.ofReal_mul, ← Real.mul_rpow hd.le (by positivity),
              ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul, Complex.ofReal_cpow hu0.le]
          have h2' : ((d : ℂ) ^ ((1 / 2 : ℂ) - 1)) * (((1 - d⁻¹ * u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) =
              ((d - u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) := by
            have hnn : 0 ≤ 1 - d⁻¹ * u := by
              have : d⁻¹ * u ≤ 1 := by rw [inv_mul_le_iff₀ hd]; linarith [hu'.2]
              linarith
            rw [hexp, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hd.le, ← Complex.ofReal_cpow hnn,
              ← Complex.ofReal_mul, ← Real.mul_rpow hd.le hnn]
            have heq : d * (1 - d⁻¹ * u) = d - u := by field_simp [hd.ne']
            rw [heq, Complex.ofReal_cpow hud'.le]
          dsimp only [Function.comp_apply]
          rw [← Complex.ofReal_sub]
          calc (d : ℂ) ^ ((1 / 2 : ℂ) - 1) * (d : ℂ) ^ ((1 / 2 : ℂ) - 1) *
                ((↑(d⁻¹ * u) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - ↑(d⁻¹ * u)) ^ ((1 / 2 : ℂ) - 1))
              = ((d : ℂ) ^ ((1 / 2 : ℂ) - 1) * (↑(d⁻¹ * u) : ℂ) ^ ((1 / 2 : ℂ) - 1)) *
                ((d : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((1 - d⁻¹ * u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) := by
                  simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
            _ = (u : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((d - u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) := by
                  rw [h1', h2']
    rw [hbeta, Real.Gamma_one_half_eq, div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.mul_self_sqrt Real.pi_pos.le]
  · rw [if_neg hd]
    have hempty : Ioo (0 : ℝ) d = ∅ := Set.Ioo_eq_empty hd
    rw [hempty, setIntegral_empty, zero_div]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [halfSpikeIntegral_eq, halfSpikeIntegral_eq]
  constructor
  · by_cases h : c + t < x <;> simp [h, sub_pos]
  · by_cases h : x < c + t <;> simp [h, sub_pos]
