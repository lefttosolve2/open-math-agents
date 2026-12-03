import OMAStatements.S_mo_219416
import Mathlib

theorem OMA.ibp219416 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B u v : ℝ) :
    ∫ t in u..v, (A + B * t) * (-(deriv (deriv f) t))
      = -((A + B * v) * deriv f v - B * f v) + ((A + B * u) * deriv f u - B * f u) := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have h := hf
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h
    exact h.deriv'
  have hd2 : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun t => -((A + B * t) * deriv f t - B * f t))
        ((A + B * t) * (-(deriv (deriv f) t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => A + B * t) B t := by
      have h0 := ((hasDerivAt_id t).const_mul B).const_add A
      simpa using h0
    have h2 := h1.mul (hd2 t).hasDerivAt
    have h3 := (hd1 t).hasDerivAt.const_mul B
    have h4 : HasDerivAt (fun t => -((A + B * t) * deriv f t - B * f t))
        (-(B * deriv f t + (A + B * t) * deriv (deriv f) t - B * deriv f t)) t :=
      (h2.sub h3).neg
    exact h4.congr_deriv (by ring)
  have hcont : Continuous (fun t => (A + B * t) * (-(deriv (deriv f) t))) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul hc2.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  refine ⟨fun s t => min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t,
    fun s t => rfl, ?_, ?_⟩
  · intro f hf f0 f1 d0 d1 s hs
    have hf1 : ContDiff ℝ 1 (deriv f) := by
      have h := hf
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h
      exact h.deriv'
    have hc2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
    have hcont : Continuous (fun t => (min s t - s * t - s * (1 - s) ^ 2
        + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))) :=
      ((((continuous_const.min continuous_id).sub (continuous_const.mul continuous_id)).sub
        continuous_const).add (continuous_const.mul continuous_id)).mul hc2.neg
    show f s = ∫ t in (0 : ℝ)..1, (min s t - s * t - s * (1 - s) ^ 2
        + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
      (hcont.intervalIntegrable s 1)]
    have e1 : ∫ t in (0 : ℝ)..s, (min s t - s * t - s * (1 - s) ^ 2
          + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
        = ∫ t in (0 : ℝ)..s, (-(s * (1 - s) ^ 2) + (1 - s + s * (1 - s) * (1 - 2 * s)) * t)
            * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.1] at ht
      dsimp only
      rw [min_eq_right ht.2]
      ring
    have e2 : ∫ t in s..(1 : ℝ), (min s t - s * t - s * (1 - s) ^ 2
          + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
        = ∫ t in s..(1 : ℝ), ((s - s * (1 - s) ^ 2) + (-s + s * (1 - s) * (1 - 2 * s)) * t)
            * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.2] at ht
      dsimp only
      rw [min_eq_left ht.1]
      ring
    rw [e1, e2, OMA.ibp219416 f hf, OMA.ibp219416 f hf, f0, f1, d0, d1]
    ring
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · show min 0 t - 0 * t - 0 * (1 - 0) ^ 2 + 0 * (1 - 0) * (1 - 2 * 0) * t = 0
      rw [min_eq_left ht.1.le]
      ring
    · show min 1 t - 1 * t - 1 * (1 - 1) ^ 2 + 1 * (1 - 1) * (1 - 2 * 1) * t = 0
      rw [min_eq_right ht.2.le]
      ring
    · have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 - 3 * t)).add
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 * t - 1))
      have h' : HasDerivAt (fun s => min s t - s * t - s * (1 - s) ^ 2
          + s * (1 - s) * (1 - 2 * s) * t) 0 0 := by
        refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
        · simp
        · filter_upwards [Iio_mem_nhds ht.1] with s hs
          show min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
            = (2 - 3 * t) * s ^ 2 + (2 * t - 1) * s ^ 3
          rw [min_eq_left (le_of_lt hs)]
          ring
      exact h'.hasDerivWithinAt
    · have h := ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul (2 - 3 * t)).add
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (2 * t - 1))).sub (hasDerivAt_id (1 : ℝ))).add
          (hasDerivAt_const (1 : ℝ) t)
      have h' : HasDerivAt (fun s => min s t - s * t - s * (1 - s) ^ 2
          + s * (1 - s) * (1 - 2 * s) * t) 0 1 := by
        refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
        · norm_num
          ring
        · filter_upwards [Ioi_mem_nhds ht.2] with s hs
          show min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
            = (2 - 3 * t) * s ^ 2 + (2 * t - 1) * s ^ 3 - s + t
          rw [min_eq_right (le_of_lt hs)]
          ring
      exact h'.hasDerivWithinAt
