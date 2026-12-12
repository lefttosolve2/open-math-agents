import OMAStatements.S_mo_376961
open MeasureTheory Filter Topology OMA.S_mo_376961

private lemma integrate_exp (a d t : ℝ) (hd : 0 < d) :
    (∫ s in (0 : ℝ)..t, a * Real.exp (-(d * s))) =
      a / d * (1 - Real.exp (-(d * t))) := by
  let F : ℝ → ℝ := fun s => -(a / d) * Real.exp (-(d * s))
  have hF (s : ℝ) : HasDerivAt F (a * Real.exp (-(d * s))) s := by
    have h := ((((hasDerivAt_id' s).const_mul d).neg).exp).const_mul (-(a / d))
    convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (fun x _ => hF x) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, mul_zero, neg_zero, Real.exp_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_376961.main := by
  intro E _ _ _ _ _ _ α b c ha _ hb hc μ _ Ψ hμ hh R hn hs
  let m := c ^ α / (α * b)
  have hm : 0 < m := by unfold m; positivity
  let ν := μ.map (fun x => m ^ α⁻¹ • x)
  have hp : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hv (u : E) : charFun ν u = (Real.exp (-(m * Ψ u)) : ℂ) := by
    unfold ν
    rw [charFun_map_smul, hμ, hh _ (by positivity), Real.rpow_inv_rpow hm.le ha.ne']
  have hf (t : ℝ) (u : E) : Ψ (flow b R t u) =
      Real.exp (-(α * b * t)) * Ψ u := by
    unfold flow
    rw [hh _ (Real.exp_pos _), hs, ← Real.exp_mul]
    ring_nf
  have hi (t : ℝ) (u : E) :
      (∫ s in (0 : ℝ)..t, Ψ (c • flow b R s u)) =
        m * Ψ u * (1 - Real.exp (-(α * b * t))) := by
    have h (s : ℝ) : Ψ (c • flow b R s u) =
        (c ^ α * Ψ u) * Real.exp (-(α * b * s)) := by
      rw [hh c hc, hf]
      ring
    simp_rw [h]
    rw [integrate_exp _ _ _ (mul_pos ha hb)]
    unfold m
    ring
  have stat : Stationary b c R Ψ ν := by
    refine ⟨hp, fun t _ u => ?_⟩
    rw [hv, hv, hf, hi, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  refine ⟨stat, hv, ?_⟩
  intro ρ hρ
  have : IsProbabilityMeasure ρ := hρ.1
  apply Measure.ext_of_charFun
  funext u
  have ht : Tendsto (fun t => flow b R t u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [flow, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hn]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hb)).mul_const ‖u‖
  have hlim (σ : Measure E) [IsProbabilityMeasure σ] :
      Tendsto (fun t => charFun σ (flow b R t u)) atTop (𝓝 1) := by
    have h0 : charFun σ 0 = 1 := by simp [charFun_zero, Measure.real]
    rw [← h0]
    exact (continuous_charFun.tendsto _).comp ht
  have he : (fun t => charFun ρ u * charFun ν (flow b R t u)) =ᶠ[atTop]
      (fun t => charFun ν u * charFun ρ (flow b R t u)) := by
    filter_upwards [eventually_ge_atTop 0] with t h
    rw [← hρ.2 t h u, ← stat.2 t h u]
    ring
  simpa using tendsto_nhds_unique
    (((hlim ν).const_mul (charFun ρ u)).congr' he)
    ((hlim ρ).const_mul (charFun ν u))




