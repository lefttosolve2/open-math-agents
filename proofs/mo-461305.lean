import OMAStatements.S_mo_461305

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.X_mo_461305

theorem formula {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (OMA.S_mo_461305.mixture w v) t =
      ∑ i, ((w i * Real.exp (-(v i * t ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [charFun_apply, OMA.S_mo_461305.mixture, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ← charFun_apply, charFun_gaussianReal,
      ENNReal.toReal_ofReal (hw i)]
    push_cast
    rw [Complex.real_smul]
    congr 2
    ring
  · intro i _
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) :=
      ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑(inner ℝ x t) * Complex.I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]

end OMA.X_mo_461305

open OMA.X_mo_461305 in
theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  have hre : ∀ t, (charFun (OMA.S_mo_461305.mixture w v) t).re =
      ∑ i, w i * Real.exp (-(v i * t ^ 2 / 2)) := by
    intro t; rw [formula w v hw t, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [formula w v hw t, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _
  · intro s hs t ht hst
    simp only
    rw [hre, hre]
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra h; push_neg at h
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.exp_le_exp.mpr
      have hvi : (0 : ℝ) ≤ v i := (v i).2
      have : s ^ 2 ≤ t ^ 2 := by nlinarith [mem_Ioi.mp hs]
      nlinarith
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      apply mul_lt_mul_of_pos_left _ hj
      apply Real.exp_lt_exp.mpr
      have hvj : (0 : ℝ) < v j := hv j
      have : s ^ 2 < t ^ 2 := by nlinarith [mem_Ioi.mp hs]
      nlinarith
  · have : Tendsto (fun t : ℝ => ∑ i, ((w i * Real.exp (-(v i * t ^ 2 / 2)) : ℝ) : ℂ)) atTop
        (𝓝 (∑ i : Fin n, ((0 : ℝ) : ℂ))) := by
      apply tendsto_finsetSum
      intro i _
      apply (Complex.continuous_ofReal.tendsto 0).comp
      have h1 : Tendsto (fun t : ℝ => -(v i * t ^ 2 / 2)) atTop atBot := by
        apply tendsto_neg_atTop_atBot.comp
        apply Tendsto.atTop_div_const (by norm_num)
        exact (tendsto_pow_atTop (by norm_num)).const_mul_atTop (hv i)
      have := (Real.tendsto_exp_atBot.comp h1).const_mul (w i)
      simpa using this
    simp only [Complex.ofReal_zero, Finset.sum_const_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    rw [formula w v hw t]
