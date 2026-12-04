import OMAStatements.S_mo_461305

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  -- Compute charFun (mixture w v) t = ∑ i, (w i : ℂ) * Real.exp (-(v i : ℝ) * t ^ 2 / 2)
  have hchar : ∀ t : ℝ,
      charFun (OMA.S_mo_461305.mixture w v) t =
        ((∑ i : Fin n, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    intro t
    unfold OMA.S_mo_461305.mixture
    rw [charFun_apply_real]
    rw [integral_finset_sum_measure]
    swap
    · intro i _
      haveI : IsFiniteMeasure (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
        refine ⟨?_⟩
        simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]
      refine Integrable.of_bound ?_ 1 ?_
      · fun_prop
      · filter_upwards with x
        have h1 : ‖Complex.exp ((t * x : ℂ) * Complex.I)‖ = 1 := by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖Complex.exp ((x * t : ℂ) * Complex.I)‖ = 1 := by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
        first | exact le_of_eq h1 | exact le_of_eq h2 | (simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), Complex.real_smul]
    congr 1
    have hcg := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v i) t
    rw [charFun_apply_real] at hcg
    rw [hcg]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [hchar t, Complex.ofReal_im]
  · intro s hs t ht hst
    simp only [hchar, Complex.ofReal_re]
    have hs_pos : 0 < s := hs
    have ht_pos : 0 < t := ht
    have hsq : s ^ 2 < t ^ 2 := by nlinarith
    -- Since ∑ i, w i = 1, there exists i₀ with w i₀ > 0
    have hex_pos : ∃ i₀ : Fin n, 0 < w i₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin n, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.exp_le_exp.mpr
      have hvi : (0 : ℝ) < (v i : ℝ) := hv i
      nlinarith
    · apply mul_lt_mul_of_pos_left _ hi₀
      apply Real.exp_lt_exp.mpr
      have hvi : (0 : ℝ) < (v i₀ : ℝ) := hv i₀
      nlinarith
  · have hreal_tend : Tendsto (fun t : ℝ => ∑ i : Fin n, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      have hvi : (0 : ℝ) < (v i : ℝ) := hv i
      have hquad : Tendsto (fun t : ℝ => -((v i : ℝ) * t ^ 2 / 2)) atTop atBot := by
        have ht2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id
        have hpos : Tendsto (fun t : ℝ => (v i : ℝ) / 2 * t ^ 2) atTop atTop :=
          ht2.const_mul_atTop (by positivity)
        have hneg : Tendsto (fun t : ℝ => -((v i : ℝ) / 2 * t ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hpos
        refine hneg.congr fun t => by ring
      have hexp : Tendsto (fun t : ℝ => Real.exp (-((v i : ℝ) * t ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hquad
      simpa [mul_zero] using hexp.const_mul (w i)
    have hcomp : Tendsto (fun t : ℝ => ((∑ i : Fin n, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hreal_tend
      rwa [Complex.ofReal_zero] at h1
    exact hcomp.congr fun t => (hchar t).symm
