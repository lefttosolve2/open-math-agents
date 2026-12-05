import OMAStatements.S_mo_474411
import Mathlib

/-! Write `F u = ∫ s in 0..u, x s` and `G u = ∫ s in 0..u, g s`.
If `x` solves the equation, then `F` has derivative `x` on `(0,1]` (within that interval), so
`F u / u - G u` has derivative `(x t * t - F t) / t ^ 2 - g t = 0` there and is constant on the convex set
`(0,1]`; the equation then gives `x t = t * g t + F t / t = t * g t + G t + b`.
Conversely, if `x t = t * g t + G t + b` on `(0,1]`, then `x` is continuous and bounded there, and since
`s * G s + b * s` is a primitive of `s * g s + G s + b` we get `∫ s in 0..t, x s = t * G t + b * t`. -/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  have hG : ∀ t : ℝ, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, g s) (g t) t :=
    fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  constructor
  · rintro ⟨hx, ⟨M, hM⟩, heq⟩
    have hint : ∀ t ∈ Ioc (0:ℝ) 1, IntervalIntegrable x volume 0 t := by
      intro t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((hx.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc) M ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
      rw [Real.norm_eq_abs]
      exact hM s ⟨hs.1, hs.2.trans ht.2⟩
    have hF : ∀ t ∈ Ioc (0:ℝ) 1,
        HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, x s) (x t) (Ioc 0 1) t := by
      intro t ht
      rcases ht.2.lt_or_eq with h1 | h1
      · have hmem : Ioc (0:ℝ) 1 ∈ nhds t := Ioc_mem_nhds ht.1 h1
        exact (intervalIntegral.integral_hasDerivAt_right (hint t ht)
          ⟨Ioc 0 1, hmem, hx.aestronglyMeasurable measurableSet_Ioc⟩
          ((hx t ht).continuousAt hmem)).hasDerivWithinAt
      · subst h1
        have hmem : Ioc (0:ℝ) 1 ∈ nhdsWithin (1:ℝ) (Iic 1) := Ioc_mem_nhdsLE zero_lt_one
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic 1) (t := Iic 1)
          (hint 1 ht) ⟨Ioc 0 1, hmem, hx.aestronglyMeasurable measurableSet_Ioc⟩
          ((hx 1 ht).mono_of_mem_nhdsWithin hmem)).mono Ioc_subset_Iic_self
    have hu : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivWithinAt
        (fun u => (∫ s in (0:ℝ)..u, x s) / u - ∫ s in (0:ℝ)..u, g s) 0 (Ioc 0 1) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have e : x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t := heq t ht
      have h : HasDerivWithinAt
          (fun u => (∫ s in (0:ℝ)..u, x s) / u - ∫ s in (0:ℝ)..u, g s)
          ((x t * t - (∫ s in (0:ℝ)..t, x s) * 1) / t ^ 2 - g t) (Ioc 0 1) t :=
        ((hF t ht).div (hasDerivWithinAt_id t (Ioc 0 1)) ht0).sub (hG t).hasDerivWithinAt
      refine h.congr_deriv ?_
      rw [show x t = t * g t + (∫ s in (0:ℝ)..t, x s) / t by linarith, add_mul,
        div_mul_cancel₀ _ ht0,
        show t * g t * t + (∫ s in (0:ℝ)..t, x s) - (∫ s in (0:ℝ)..t, x s) * 1 = g t * t ^ 2 by ring,
        mul_div_assoc, div_self (pow_ne_zero 2 ht0), mul_one, sub_self]
    refine ⟨(∫ s in (0:ℝ)..1, x s) / 1 - ∫ s in (0:ℝ)..1, g s, fun t ht => ?_⟩
    have hc := (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0:ℝ)) (C := 0) hu (fun _ _ => by simp) (right_mem_Ioc.mpr zero_lt_one) ht
    rw [zero_mul] at hc
    have h0 : (∫ s in (0:ℝ)..t, x s) / t - ∫ s in (0:ℝ)..t, g s
        = (∫ s in (0:ℝ)..1, x s) / 1 - ∫ s in (0:ℝ)..1, g s :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hc)
    have e : x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t := heq t ht
    linarith
  · rintro ⟨b, hb⟩
    have hGc : Continuous fun u => ∫ s in (0:ℝ)..u, g s :=
      intervalIntegral.continuous_primitive (fun a c => hg.intervalIntegrable a c) 0
    have hh : Continuous fun t => t * g t + (∫ s in (0:ℝ)..t, g s) + b :=
      ((continuous_id.mul hg).add hGc).add continuous_const
    refine ⟨hh.continuousOn.congr hb, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hh.continuousOn (s := Icc (0:ℝ) 1))
      refine ⟨C, fun t ht => ?_⟩
      rw [hb t ht, ← Real.norm_eq_abs]
      exact hC t ⟨ht.1.le, ht.2⟩
    · intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have h1 : ∫ s in (0:ℝ)..t, x s
          = ∫ s in (0:ℝ)..t, (s * g s + (∫ r in (0:ℝ)..s, g r) + b) := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => hb s ⟨hs.1, hs.2.trans ht.2⟩)
      have h2 : ∫ s in (0:ℝ)..t, (s * g s + (∫ r in (0:ℝ)..s, g r) + b)
          = t * (∫ r in (0:ℝ)..t, g r) + b * t := by
        have hd : ∀ s ∈ uIcc (0:ℝ) t,
            HasDerivAt (fun s => s * (∫ r in (0:ℝ)..s, g r) + b * s)
              (s * g s + (∫ r in (0:ℝ)..s, g r) + b) s := by
          intro s _
          have h : HasDerivAt (fun s => s * (∫ r in (0:ℝ)..s, g r) + b * s)
              (1 * (∫ r in (0:ℝ)..s, g r) + s * g s + b * 1) s :=
            ((hasDerivAt_id' s).mul (hG s)).add ((hasDerivAt_id' s).const_mul b)
          exact h.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hh.intervalIntegrable 0 t)]
        simp only [zero_mul, mul_zero, add_zero, sub_zero]
      show x t - (∫ s in (0:ℝ)..t, x s) / t = t * g t
      rw [h1, h2, hb t ht,
        show t * (∫ r in (0:ℝ)..t, g r) + b * t = ((∫ r in (0:ℝ)..t, g r) + b) * t by ring,
        mul_div_assoc, div_self ht0, mul_one]
      ring
