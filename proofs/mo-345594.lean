import OMAStatements.S_mo_345594

open Filter MeasureTheory Set
open scoped Topology

private lemma hasDerivAt_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp ((-s) • T)) v)
      (-T ((NormedSpace.exp ((-t) • T)) v)) t := by
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • T))
      (NormedSpace.exp ((-t) • T) * (-T)) t := by
    have h := hasDerivAt_exp_smul_const (-T) t
    have hfn : (fun s : ℝ => NormedSpace.exp (s • (-T))) = (fun s : ℝ => NormedSpace.exp ((-s) • T)) := by
      ext s; rw [smul_neg, neg_smul]
    rw [hfn, smul_neg, ← neg_smul] at h
    exact h
  have hcomm : Commute ((-t) • T) (-T) := by
    simp [Commute, SemiconjBy]
  have hcomm2 : NormedSpace.exp ((-t) • T) * (-T) = (-T) * NormedSpace.exp ((-t) • T) :=
    hcomm.exp_left.eq
  rw [hcomm2] at h2
  have heval : HasDerivAt (fun s : ℝ => (ContinuousLinearMap.apply ℝ E v) (NormedSpace.exp ((-s) • T)))
      ((ContinuousLinearMap.apply ℝ E v) ((-T) * NormedSpace.exp ((-t) • T))) t :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t h2
  simpa using heval

theorem OMA.solution : type_of% @OMA.S_mo_345594.main := by
  constructor
  · intro E _ _ _ T v g hint htend
    have hFTC : ∀ R : ℝ, 0 ≤ R →
        -T (∫ t in (0 : ℝ)..R, g t) = g R - v := by
      intro R hR
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt g (-T (g t)) t := fun t _ =>
        hasDerivAt_exp_neg_smul T v t
      have hg_int : IntervalIntegrable g volume 0 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hint.mono_set Ioc_subset_Ioi_self)
      have hTg_int : IntervalIntegrable (fun t => (-T) (g t)) volume 0 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          ((-T).integrable_comp (hint.mono_set Ioc_subset_Ioi_self))
      have h1 : ∫ t in (0 : ℝ)..R, (-T) (g t) = g R - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hTg_int
      have h2 : ∫ t in (0 : ℝ)..R, (-T) (g t) = (-T) (∫ t in (0 : ℝ)..R, g t) :=
        (-T).intervalIntegral_comp_comm hg_int
      have hg0 : g 0 = v := by simp [g]
      rw [h2, hg0] at h1
      simpa using h1
    have hlim_int : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, g t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have hlim_lhs : Tendsto (fun R : ℝ => -T (∫ t in (0 : ℝ)..R, g t)) atTop
        (𝓝 (-T (∫ t in Ioi (0 : ℝ), g t))) :=
      ((-T).continuous.tendsto _).comp hlim_int
    have hlim_rhs : Tendsto (fun R : ℝ => g R - v) atTop (𝓝 (0 - v)) :=
      htend.sub tendsto_const_nhds
    have hev : (fun R : ℝ => -T (∫ t in (0 : ℝ)..R, g t)) =ᶠ[atTop] (fun R : ℝ => g R - v) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact hFTC R hR
    have heq : -T (∫ t in Ioi (0 : ℝ), g t) = 0 - v :=
      tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
    simpa using congrArg Neg.neg heq
  · intro a ha v
    have h1 := integral_exp_neg_mul_rpow zero_lt_one ha
    have h1' : ∫ x in Ioi (0 : ℝ), Real.exp (-(a * x)) = a⁻¹ := by
      have hfn : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-a * x ^ (1 : ℝ)) = Real.exp (-(a * x)) := by
        intro x _
        rw [Real.rpow_one, neg_mul]
      rw [← setIntegral_congr_fun measurableSet_Ioi hfn, h1]
      simp [Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-t * a) * v =
        (∫ t in Ioi (0 : ℝ), Real.exp (-(a * t))) * v := by
      rw [← integral_mul_const]
      congr 1; ext t; ring_nf
    rw [h2, h1']
    field_simp [ha.ne']
