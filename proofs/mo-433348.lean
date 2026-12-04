import OMAStatements.S_mo_433348

open Set MeasureTheory Filter Topology Complex ProbabilityTheory OMA.S_mo_433348
open scoped NNReal
theorem OMA.solution : type_of% @OMA.S_mo_433348.main := by
  let r (n : ℕ) : ℝ≥0 := n+1
  let t (n : ℕ) : ℝ := ((r n):ℝ)⁻¹
  let base (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(poissonMeasure (r n)).map (Nat.cast : ℕ → ℝ), (poissonMeasure _).isProbabilityMeasure_map (by fun_prop)⟩
  let μ (n : ℕ) := (base n).map (show AEMeasurable (fun x : ℝ => t n*x) (base n : Measure ℝ) by fun_prop)
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac 1,inferInstance⟩
  have cf (n : ℕ) (z : ℝ) : charFun (μ n : Measure ℝ) z =
      cexp ((r n : ℂ)*(cexp (↑(t n*z)*I)-1)) := by
    change charFun ((base n : Measure ℝ).map (fun x => t n*x)) z=_
    rw [charFun_map_mul]
    exact charFun_map_cast_poissonMeasure _ _
  refine ⟨μ,ν,fun n => ⟨r n,Measure.dirac (t n),inferInstance,fun z => ?_⟩,?_,?_⟩
  · rw [cf,integral_dirac]
    push_cast; ring_nf
  · apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro z
    have ht : Tendsto (fun n => ((t n):ℂ)) atTop (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,.of_forall fun n => ?_⟩
      · simpa [r,t,Function.comp_def,one_div] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · change (↑(t n):ℂ)≠0
        exact_mod_cast (show t n≠0 by dsimp [t,r]; positivity)
    have der : HasDerivAt (fun v : ℂ => cexp (v*(z*I))) (z*I) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).mul_const ((z:ℂ)*I)).cexp
    have lim := Complex.continuous_exp.continuousAt.tendsto.comp (der.tendsto_slope_zero.comp ht)
    simp_rw [cf]
    change Tendsto _ _ (𝓝 (charFun (Measure.dirac (1:ℝ)) z))
    simpa [Function.comp_def,smul_eq_mul,t,Real.inner_apply,mul_assoc] using lim
  · rintro ⟨lam,η,hprob,h⟩
    letI := hprob
    let u (x : ℝ) := cexp (↑(Real.pi*x)*I)
    have hu (x : ℝ) : ‖u x‖=1 := by simp [u,Complex.norm_exp]
    have iu : Integrable u η := (integrable_const (μ := η) (1:ℝ)).mono' (by dsimp [u]; fun_prop) (.of_forall fun x => (hu x).le)
    let A := ∫ x,u x ∂η
    have normA : ‖A‖≤1 := by simpa [A] using norm_integral_le_of_norm_le_const (μ := η) (.of_forall fun x => (hu x).le)
    have he := h Real.pi
    change charFun (Measure.dirac (1:ℝ)) Real.pi=cexp ((lam:ℂ)*∫ x,(cexp (↑Real.pi*↑x*I)-1) ∂η) at he
    simp only [charFun_dirac,Real.inner_apply,mul_one,one_mul,Complex.exp_pi_mul_I] at he
    simp_rw [←Complex.ofReal_mul] at he
    change (-1:ℂ)=cexp ((lam:ℂ)*∫ x,(u x-1) ∂η) at he
    rw [integral_sub iu (integrable_const _),integral_const,probReal_univ,one_smul] at he
    change (-1:ℂ)=cexp ((lam:ℂ)*(A-1)) at he
    have hn := congrArg norm he
    simp only [norm_neg,norm_one,Complex.norm_exp,←Real.exp_zero] at hn
    have hr := Real.exp_injective hn
    simp [Complex.mul_re] at hr
    by_cases hl : (lam:ℝ)=0
    · have hc : (lam:ℂ)=0 := by exact_mod_cast hl
      norm_num [hc] at he
    · have re : A.re=1 := by
        rcases hr with h|h
        · exact (hl (by simp [h])).elim
        · linarith
      have sq := sq_le_sq₀ (norm_nonneg A) (by norm_num : (0:ℝ)≤1) |>.mpr normA
      rw [Complex.sq_norm,Complex.normSq_apply,re] at sq
      have im : A.im=0 := by nlinarith [sq_nonneg A.im]
      have eq : A=1 := Complex.ext re im
      norm_num [eq] at he
