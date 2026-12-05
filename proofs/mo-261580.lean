import OMAStatements.S_mo_261580

open MeasureTheory ProbabilityTheory Set Real

namespace OMA.P_mo_261580

open OMA.S_mo_261580

private lemma expMeasure_one_Iic (x : ℝ) :
    expMeasure 1 (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-x) else 0) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcdf := cdf_expMeasure_eq zero_lt_one x
  rw [one_mul, ProbabilityTheory.cdf_eq_real, Measure.real_def] at hcdf
  have hfin : expMeasure 1 (Iic x) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, hcdf]

private lemma expMeasure_one_Iic_zero : expMeasure 1 (Iic (0 : ℝ)) = 0 := by
  rw [expMeasure_one_Iic]
  simp

private lemma gammaPDF_one_one (u : ℝ) :
    gammaPDF 1 1 u = ENNReal.ofReal (if 0 ≤ u then Real.exp (-u) else 0) := by
  unfold gammaPDF gammaPDFReal
  split_ifs with hu
  · simp [Real.Gamma_one]
  · simp

private lemma hypoexp_two_Iic (x : ℝ) :
    hypoexp [1, 1] (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - (1 + x) * Real.exp (-x) else 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  simp only [hypoexp]
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hm measurableSet_Iic]
  let S : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic x
  have hS : MeasurableSet S := hm measurableSet_Iic
  rw [Measure.prod_apply hS]
  have hslice : ∀ u : ℝ, Prod.mk u ⁻¹' S = Iic (x - u) := by
    intro u; ext v; simp [S, le_sub_iff_add_le']
  simp_rw [hslice, expMeasure_one_Iic]
  change ∫⁻ u : ℝ, ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0)
      ∂(volume.withDensity (gammaPDF 1 1)) = _
  have hmeas_g : Measurable (gammaPDF 1 1) := by
    have : gammaPDF 1 1 = fun u => ENNReal.ofReal (if 0 ≤ u then Real.exp (-u) else 0) :=
      funext gammaPDF_one_one
    rw [this]
    exact Measurable.ennreal_ofReal
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (Real.continuous_exp.measurable.comp measurable_neg) measurable_const)
  have hmeas_f : Measurable (fun u : ℝ => ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0)) :=
    Measurable.ennreal_ofReal
      (Measurable.ite (measurableSet_le measurable_const (measurable_const.sub measurable_id))
        (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id).neg))
        measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_g hmeas_f]
  simp only [Pi.mul_apply, gammaPDF_one_one]
  split_ifs with hx
  · -- `0 ≤ x`: integrand is supported on `[0, x]` where it equals `exp(-u) * (1 - exp(-(x - u)))`.
    have hpt : ∀ u : ℝ,
        ENNReal.ofReal (if 0 ≤ u then Real.exp (-u) else 0) *
          ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0) =
        (Icc (0 : ℝ) x).indicator (fun u => ENNReal.ofReal (Real.exp (-u) - Real.exp (-x))) u := by
      intro u
      by_cases hu : u ∈ Icc (0 : ℝ) x
      · rw [Set.indicator_of_mem hu, if_pos hu.1, if_pos (by linarith [hu.2]),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_sub, mul_one, ← Real.exp_add]
        have : -u + -(x - u) = -x := by ring
        rw [this]
      · rw [Set.indicator_of_notMem hu]
        by_cases h0 : 0 ≤ u
        · have hgt : ¬ (0 ≤ x - u) := by
            intro hle; exact hu ⟨h0, by linarith⟩
          rw [if_neg hgt, ENNReal.ofReal_zero, mul_zero]
        · rw [if_neg h0, ENNReal.ofReal_zero, zero_mul]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Icc]
    have hnonneg : ∀ u ∈ Icc (0 : ℝ) x, 0 ≤ Real.exp (-u) - Real.exp (-x) := by
      intro u hu
      have : -x ≤ -u := by linarith [hu.2]
      linarith [Real.exp_le_exp.mpr this]
    have hcont : Continuous (fun u : ℝ => Real.exp (-u) - Real.exp (-x)) := by fun_prop
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-u) - Real.exp (-x)) (Icc (0 : ℝ) x) volume :=
      hcont.continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-t) - Real.exp (-x) * t)
        (Real.exp (-u) - Real.exp (-x)) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u := by
        have := ((hasDerivAt_id u).fun_neg.exp).fun_neg
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-x) * t) (Real.exp (-x)) u := by
        simpa using (hasDerivAt_id u).const_mul (Real.exp (-x))
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable 0 x)]
    simp only [neg_zero, Real.exp_zero, mul_zero, sub_zero]
    ring
  · -- `x < 0`: for every `u`, either `u < 0` or `x - u < 0`, so the product is `0`.
    have hpt : ∀ u : ℝ,
        ENNReal.ofReal (if 0 ≤ u then Real.exp (-u) else 0) *
          ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0) = 0 := by
      intro u
      by_cases h0 : 0 ≤ u
      · rw [if_pos h0, if_neg (by linarith), ENNReal.ofReal_zero, mul_zero]
      · rw [if_neg h0, ENNReal.ofReal_zero, zero_mul]
    simp_rw [hpt, lintegral_zero, ENNReal.ofReal_zero]

private noncomputable def g (x : ℝ) : ℝ := x - Real.log (1 + x)

private lemma g_strictMonoOn : StrictMonoOn g (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · refine continuousOn_id.sub ?_
    refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
    intro x hx; linarith [Set.mem_Ici.mp hx]
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    have hpos : 0 < 1 + x := by linarith
    have hd : HasDerivAt g (1 - 1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      exact (hasDerivAt_id x).sub (h1.log hpos.ne')
    rw [hd.deriv]
    have : 1 / (1 + x) < 1 := (div_lt_one hpos).mpr (by linarith)
    linarith

private lemma g_exists_root {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : ℝ, 0 ≤ x ∧ g x = t := by
  have hcont : ContinuousOn g (Icc 0 (2 * t + 2)) := by
    refine continuousOn_id.sub ?_
    refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
    intro x hx; linarith [hx.1]
  have hg0 : g 0 = 0 := by simp [g]
  have hge : t ≤ g (2 * t + 2) := by
    dsimp only [g]
    have hlog : Real.log (1 + (2 * t + 2)) ≤ t + 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have hexp : 1 + (t + 2) + (t + 2) ^ 2 / 2 ≤ Real.exp (t + 2) := by
        have h := Real.sum_le_exp_of_nonneg (x := t + 2) (by linarith) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at h
        linarith
      nlinarith
    linarith
  have hmem : t ∈ Icc (g 0) (g (2 * t + 2)) := ⟨by linarith, hge⟩
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * t + 2) hcont hmem
  exact ⟨x, hxIcc.1, hxeq⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro hmain
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  haveI : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let posSet : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
  have hpos_meas : MeasurableSet posSet :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hpos_ae : ∀ᵐ p ∂μ, p ∈ posSet := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | p ∉ posSet} ⊆ (Iic 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0) := by
      rintro ⟨u, v⟩ hp
      simp only [Set.mem_setOf_eq, posSet, not_and_or, not_lt] at hp
      rcases hp with hu | hv
      · exact Or.inl ⟨hu, trivial⟩
      · exact Or.inr ⟨trivial, hv⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, expMeasure_one_Iic_zero, zero_mul]
    · rw [Measure.prod_prod, expMeasure_one_Iic_zero, mul_zero]
  let X : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ 0 < p.2 then p.1 + p.2 else 1
  let Y : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ 0 < p.2 then p.1 else 0
  let X' : ℝ × ℝ → ℝ := X
  let Y' : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ 0 < p.2 then g (p.1 + p.2) else 0
  have hXm : Measurable X := Measurable.ite hpos_meas (measurable_fst.add measurable_snd) measurable_const
  have hYm : Measurable Y := Measurable.ite hpos_meas measurable_fst measurable_const
  have hY'm : Measurable Y' := by
    refine Measurable.ite hpos_meas ?_ measurable_const
    have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    exact hadd.sub ((measurable_const.add hadd).log)
  have hX_map : μ.map X = hypoexp [1, 1] := by
    have hae : X =ᵐ[μ] (fun p : ℝ × ℝ => p.1 + p.2) := by
      filter_upwards [hpos_ae] with p hp
      have hp' : 0 < p.1 ∧ 0 < p.2 := hp
      simp [X, if_pos hp']
    rw [Measure.map_congr hae]
    rfl
  have hY_map : μ.map Y = hypoexp [1] := by
    have hae : Y =ᵐ[μ] Prod.fst := by
      filter_upwards [hpos_ae] with p hp
      have hp' : 0 < p.1 ∧ 0 < p.2 := hp
      simp [Y, if_pos hp']
    rw [Measure.map_congr hae, Measure.map_fst_prod]
    simp [hypoexp]
  have hY'_map : μ.map Y' = hypoexp [1] := by
    haveI : IsProbabilityMeasure (μ.map Y') := Measure.isProbabilityMeasure_map hY'm.aemeasurable
    haveI : IsProbabilityMeasure (hypoexp [1]) := by
      change IsProbabilityMeasure (expMeasure 1); infer_instance
    refine Measure.eq_of_cdf (μ.map Y') (hypoexp [1]) (StieltjesFunction.ext fun t => ?_)
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, Measure.map_apply hY'm measurableSet_Iic]
    change (μ (Y' ⁻¹' Iic t)).toReal = cdf (expMeasure 1) t
    rw [cdf_expMeasure_eq zero_lt_one t, one_mul]
    by_cases ht : 0 ≤ t
    · rw [if_pos ht]
      obtain ⟨x, hx0, hgx⟩ := g_exists_root ht
      have hset : Y' ⁻¹' Iic t =ᵐ[μ] X ⁻¹' Iic x := by
        filter_upwards [hpos_ae] with p hp
        apply propext
        change Y' p ≤ t ↔ X p ≤ x
        have hp' : 0 < p.1 ∧ 0 < p.2 := hp
        have hsum0 : 0 ≤ p.1 + p.2 := by linarith [hp'.1, hp'.2]
        simp only [Y', X, if_pos hp', ← hgx]
        exact ⟨fun hle => by
          by_contra hgt
          push_neg at hgt
          linarith [g_strictMonoOn hx0 hsum0 hgt],
          fun hle => g_strictMonoOn.monotoneOn hsum0 hx0 hle⟩
      rw [measure_congr hset, ← Measure.map_apply hXm measurableSet_Iic, hX_map,
        hypoexp_two_Iic, if_pos hx0]
      have hexp_eq : (1 + x) * Real.exp (-x) = Real.exp (-t) := by
        have h1 : Real.log (1 + x) = x - t := by dsimp only [g] at hgx; linarith
        have h2 : 1 + x = Real.exp (x - t) := by
          rw [← h1, Real.exp_log (by linarith)]
        rw [h2, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq, ENNReal.toReal_ofReal]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    · rw [if_neg ht]
      have hnull : μ (Y' ⁻¹' Iic t) = 0 := by
        refine measure_mono_null (t := posSetᶜ) ?_ ?_
        · intro p hp
          intro hpos
          have hp' : 0 < p.1 ∧ 0 < p.2 := hpos
          have hY'p : Y' p = g (p.1 + p.2) := if_pos hp'
          have hge0 : 0 ≤ g (p.1 + p.2) := by
            have h1 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by show (0 : ℝ) ≤ 0; rfl
            have h2 : p.1 + p.2 ∈ Set.Ici (0 : ℝ) := by
              show (0 : ℝ) ≤ p.1 + p.2
              linarith [hp'.1, hp'.2]
            have h3 : (0 : ℝ) ≤ p.1 + p.2 := by linarith [hp'.1, hp'.2]
            simpa [g] using g_strictMonoOn.monotoneOn h1 h2 h3
          have hle : Y' p ≤ t := hp
          linarith
        · exact ae_iff.mp hpos_ae
      rw [hnull, ENNReal.toReal_zero]
  have hlt1 : ∀ p, Y p < X p := by
    intro p
    dsimp only [X, Y]
    split_ifs with hp
    · linarith [hp.2]
    · norm_num
  have hlt2 : ∀ p, Y' p < X' p := by
    intro p
    dsimp only [X', X, Y', g]
    split_ifs with hp
    · have hlog : 0 < Real.log (1 + (p.1 + p.2)) :=
        Real.log_pos (by linarith [hp.1, hp.2])
      linarith
    · norm_num
  have heq := hmain [1, 1] [1] (by simp) (by simp)
    (by simp) (by simp) (ℝ × ℝ) μ X Y X' Y' hXm hYm hXm hY'm
    hX_map hY_map hX_map hY'_map hlt1 hlt2
  -- Evaluate both pushforward measures on `Iic 1`: they disagree (`1 - e⁻¹` vs `1 - e^(2 - e)`).
  have h1 := congrArg (fun ν : Measure ℝ => ν (Iic (1 : ℝ))) heq
  have hlhs : μ.map (fun p => X p - Y p) (Iic 1) = ENNReal.ofReal (1 - Real.exp (-1)) := by
    have hae : (fun p => X p - Y p) =ᵐ[μ] Prod.snd := by
      filter_upwards [hpos_ae] with p hp
      simp [X, Y, posSet] at hp ⊢
      rw [if_pos hp, if_pos hp]
      ring
    rw [Measure.map_congr hae, Measure.map_snd_prod]
    simp [expMeasure_one_Iic]
  have hrhs : μ.map (fun p => X' p - Y' p) (Iic 1) = ENNReal.ofReal (1 - Real.exp (2 - Real.exp 1)) := by
    have hsubm : Measurable (fun p => X' p - Y' p) := hXm.sub hY'm
    rw [Measure.map_apply hsubm measurableSet_Iic]
    have hset : (fun p => X' p - Y' p) ⁻¹' Iic 1 =ᵐ[μ] X ⁻¹' Iic (Real.exp 1 - 1) := by
      filter_upwards [hpos_ae] with p hp
      apply propext
      change X' p - Y' p ≤ 1 ↔ X p ≤ Real.exp 1 - 1
      have hp' : 0 < p.1 ∧ 0 < p.2 := hp
      simp only [X', X, Y', g, if_pos hp', sub_sub_cancel]
      rw [Real.log_le_iff_le_exp (by linarith [hp'.1, hp'.2])]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [measure_congr hset, ← Measure.map_apply hXm measurableSet_Iic, hX_map, hypoexp_two_Iic]
    have he1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    rw [if_pos he1]
    congr 1
    have hsimp : (1 + (Real.exp 1 - 1)) * Real.exp (-(Real.exp 1 - 1)) = Real.exp (2 - Real.exp 1) := by
      have : 1 + (Real.exp 1 - 1) = Real.exp 1 := by ring
      rw [this, ← Real.exp_add]
      congr 1; ring
    rw [hsimp]
  rw [hlhs, hrhs] at h1
  have h1' := congrArg ENNReal.toReal h1
  have hposL : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hposR : 0 ≤ 1 - Real.exp (2 - Real.exp 1) := by
    have he2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith [Real.exp_le_one_iff.mpr (by linarith : 2 - Real.exp 1 ≤ 0)]
  rw [ENNReal.toReal_ofReal hposL, ENNReal.toReal_ofReal hposR] at h1'
  have hlt_exp : Real.exp (-1) < Real.exp (2 - Real.exp 1) := by
    apply Real.exp_lt_exp.mpr
    linarith [Real.exp_one_lt_d9]
  linarith

end OMA.P_mo_261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) :=
  OMA.P_mo_261580.disproof
