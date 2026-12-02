import OMAStatements.S_mo_474411
import Mathlib

open MeasureTheory Set

/-- The primitive of a continuous function is differentiable everywhere. -/
theorem OMA.primDeriv474411 (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- The explicit formula solves the equation: d/ds (s G(s) + b s) = s g(s) + G(s) + b. -/
theorem OMA.backward474411 (g x : ℝ → ℝ) (hg : Continuous g) (b : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, x t = t * g t + (∫ s in (0:ℝ)..t, g s) + b) :
    OMA.S_mo_474411.Solves (fun t => t * g t) x := by
  have hGd : ∀ t, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, g s) (g t) t := OMA.primDeriv474411 g hg
  have hGc : Continuous (fun u => ∫ s in (0:ℝ)..u, g s) :=
    continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt
  have hFc : Continuous (fun t => t * g t + (∫ s in (0:ℝ)..t, g s) + b) :=
    ((continuous_id.mul hg).add hGc).add continuous_const
  refine ⟨hFc.continuousOn.congr h, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hFc.continuousOn (s := Icc (0:ℝ) 1))
    refine ⟨C, fun t ht => ?_⟩
    rw [h t ht, ← Real.norm_eq_abs]
    exact hC t ⟨ht.1.le, ht.2⟩
  · intro t ht
    have h1 : ∫ s in (0:ℝ)..t, x s
        = ∫ s in (0:ℝ)..t, (s * g s + (∫ r in (0:ℝ)..s, g r) + b) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht.1.le] at hs
      exact h s ⟨hs.1, hs.2.trans ht.2⟩
    have h2 : ∫ s in (0:ℝ)..t, (s * g s + (∫ r in (0:ℝ)..s, g r) + b)
        = t * (∫ r in (0:ℝ)..t, g r) + b * t := by
      have hd : ∀ s ∈ uIcc (0:ℝ) t,
          HasDerivAt (fun s => s * (∫ r in (0:ℝ)..s, g r) + b * s)
            (s * g s + (∫ r in (0:ℝ)..s, g r) + b) s := by
        intro s _
        have h3 := ((hasDerivAt_id' s).mul (hGd s)).add ((hasDerivAt_id' s).const_mul b)
        have e4 : 1 * (∫ r in (0:ℝ)..s, g r) + s * g s + b * 1
            = s * g s + (∫ r in (0:ℝ)..s, g r) + b := by ring
        rw [e4] at h3
        exact h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hFc.intervalIntegrable _ _)]
      simp
    have ht0 : t ≠ 0 := ht.1.ne'
    show x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t
    rw [h1, h2, h t ht]
    field_simp
    ring

/-- Every bounded continuous solution is the formula plus a constant: X(t)/t - G(t) has zero derivative. -/
theorem OMA.forward474411 (g x : ℝ → ℝ) (hg : Continuous g)
    (hs : OMA.S_mo_474411.Solves (fun t => t * g t) x) :
    ∃ b : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, x t = t * g t + (∫ s in (0:ℝ)..t, g s) + b := by
  obtain ⟨hxc, ⟨M, hM⟩, heq⟩ := hs
  have hGd : ∀ t, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, g s) (g t) t := OMA.primDeriv474411 g hg
  have hxi : IntegrableOn x (Ioc (0:ℝ) 1) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound (hxc.aestronglyMeasurable measurableSet_Ioc) M
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs]; exact hM t ht))
  have hXc : ContinuousOn (fun u => ∫ s in (0:ℝ)..u, x s) (Icc (0:ℝ) 1) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := x)
      (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hxi.congr_set_ae Ioc_ae_eq_Icc.symm)
    rwa [uIcc_of_le zero_le_one] at h0
  have hXd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, x s) (x t) t := by
    intro t ht
    have hint : IntervalIntegrable x volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      exact hxi.mono_set (Ioc_subset_Ioc_right ht.2.le)
    have hco : ContinuousOn x (Ioo (0:ℝ) 1) := hxc.mono Ioo_subset_Ioc_self
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hco.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hco.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hφd : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun u => (∫ s in (0:ℝ)..u, x s) / u - ∫ s in (0:ℝ)..u, g s) 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1 := ((hXd t ht).div (hasDerivAt_id' t) ht0).sub (hGd t)
    have e : x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t := heq t ⟨ht.1, ht.2.le⟩
    have e2 : x t = t * g t + (∫ s in (0:ℝ)..t, x s) / t := by linarith
    have e3 : (x t * t - (∫ s in (0:ℝ)..t, x s) * 1) / t ^ 2 - g t = 0 := by
      rw [e2]
      field_simp
      ring
    rw [e3] at h1
    exact h1
  have hφc : ContinuousOn (fun u => (∫ s in (0:ℝ)..u, x s) / u - ∫ s in (0:ℝ)..u, g s)
      (Ioc (0:ℝ) 1) := by
    refine ContinuousOn.sub
      (ContinuousOn.div (hXc.mono Ioc_subset_Icc_self) continuousOn_id fun t ht => ht.1.ne') ?_
    exact (continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt).continuousOn
  refine ⟨(∫ s in (0:ℝ)..1, x s) / 1 - ∫ s in (0:ℝ)..1, g s, fun t ht => ?_⟩
  have hconst := constant_of_has_deriv_right_zero
    (f := fun u => (∫ s in (0:ℝ)..u, x s) / u - ∫ s in (0:ℝ)..u, g s) (a := t) (b := 1)
    (hφc.mono fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩)
    (fun s hs => (hφd s ⟨ht.1.trans_le hs.1, hs.2⟩).hasDerivWithinAt) 1 ⟨ht.2, le_rfl⟩
  have e : x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t := heq t ht
  have hc : (∫ s in (0:ℝ)..1, x s) / 1 - ∫ s in (0:ℝ)..1, g s
      = (∫ s in (0:ℝ)..t, x s) / t - ∫ s in (0:ℝ)..t, g s := hconst
  rw [hc]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_474411.main :=
  fun g x hg => ⟨OMA.forward474411 g x hg, fun ⟨b, hb⟩ => OMA.backward474411 g x hg b hb⟩
