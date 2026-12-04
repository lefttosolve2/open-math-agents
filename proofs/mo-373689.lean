import OMAStatements.S_mo_373689

namespace OMA.P_mo_373689

open OMA.S_mo_373689 Set

theorem solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hf_diff : ∀ t : ℝ, HasDerivAt f (deriv f t) t :=
    fun t => (hf.differentiable (by simp) t).hasDerivAt
  have hper_f2 : Function.Periodic (fun t => (f t) ^ 2) ℓ := fun t => by dsimp only; rw [hper t]
  have hper_f' : Function.Periodic (deriv f) ℓ := by
    intro t
    have h1 : HasDerivAt (fun s => f (s + ℓ)) (deriv f (t + ℓ)) t := by
      have hc := (hf_diff (t + ℓ)).comp t ((hasDerivAt_id t).add_const ℓ)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have heq : (fun s => f (s + ℓ)) = f := funext hper
    rw [heq] at h1
    exact h1.unique (hf_diff t)
  have hper_abs : Function.Periodic (fun t => |deriv f t|) ℓ := fun t => by dsimp only; rw [hper_f' t]
  have hper_f'2 : Function.Periodic (fun t => (deriv f t) ^ 2) ℓ := fun t => by dsimp only; rw [hper_f' t]
  -- Pick y ∈ [x, x + ℓ] minimizing (f t)^2!
  have hne : (Icc x (x + ℓ)).Nonempty := ⟨x, le_rfl, by linarith⟩
  obtain ⟨y, hy_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn hne (hf_cont.pow 2).continuousOn
  have hxy : x ≤ y := hy_mem.1
  have hyxℓ : y ≤ x + ℓ := hy_mem.2
  -- Bound (f y)^2 ≤ (1/ℓ) * ∫_0^ℓ (f t)^2 dt
  have hfy_bound : ℓ * (f y) ^ 2 ≤ ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 := by
    have h1 : ∫ t in x..(x + ℓ), (f y) ^ 2 ≤ ∫ t in x..(x + ℓ), (f t) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hf_cont.pow 2).intervalIntegrable x (x + ℓ)) fun t ht => hy_min ht
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    have hshift : (∫ t in x..(x + ℓ), (f t) ^ 2) = ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 := by
      simpa using hper_f2.intervalIntegral_add_eq x 0
    linarith
  -- Bound 2 * |f x - f y| ≤ ∫_0^ℓ |deriv f t| dt via the two arcs [x, y] and [y, x + ℓ]!
  have hdiff_bound : 2 * |f x - f y| ≤ ∫ t in (0 : ℝ)..ℓ, |deriv f t| := by
    have h1 : |f y - f x| ≤ ∫ t in x..y, |deriv f t| := by
      have hftc : (∫ t in x..y, deriv f t) = f y - f x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf_diff t)
          (hf'_cont.intervalIntegrable x y)
      rw [← hftc]
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm hxy (f := deriv f)
    have h2 : |f (x + ℓ) - f y| ≤ ∫ t in y..(x + ℓ), |deriv f t| := by
      have hftc : (∫ t in y..(x + ℓ), deriv f t) = f (x + ℓ) - f y :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf_diff t)
          (hf'_cont.intervalIntegrable y (x + ℓ))
      rw [← hftc]
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm hyxℓ (f := deriv f)
    rw [hper x] at h2
    rw [abs_sub_comm] at h1
    have hsum : (∫ t in x..y, |deriv f t|) + (∫ t in y..(x + ℓ), |deriv f t|) =
        ∫ t in x..(x + ℓ), |deriv f t| :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf'_cont.abs.intervalIntegrable x y) (hf'_cont.abs.intervalIntegrable y (x + ℓ))
    have hshift : (∫ t in x..(x + ℓ), |deriv f t|) = ∫ t in (0 : ℝ)..ℓ, |deriv f t| := by
      simpa using hper_abs.intervalIntegral_add_eq x 0
    linarith
  -- Cauchy-Schwarz: (∫_0^ℓ |deriv f t|)^2 ≤ ℓ * ∫_0^ℓ (deriv f t)^2!
  have hCS : (∫ t in (0 : ℝ)..ℓ, |deriv f t|) ^ 2 ≤ ℓ * ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 := by
    let c : ℝ := (∫ t in (0 : ℝ)..ℓ, |deriv f t|) / ℓ
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..ℓ, (|deriv f t| - c) ^ 2 :=
      intervalIntegral.integral_nonneg hℓ.le fun t _ => sq_nonneg _
    have hexpand : (fun t : ℝ => (|deriv f t| - c) ^ 2) =
        fun t => ((deriv f t) ^ 2 - (2 * c) * |deriv f t|) + c ^ 2 := by
      ext t
      rw [sub_sq, sq_abs]
      ring
    rw [hexpand] at hnn
    have hint1 : IntervalIntegrable (fun t => (deriv f t) ^ 2) MeasureTheory.volume 0 ℓ :=
      (hf'_cont.pow 2).intervalIntegrable 0 ℓ
    have hint2 : IntervalIntegrable (fun t => (2 * c) * |deriv f t|) MeasureTheory.volume 0 ℓ :=
      (hf'_cont.abs.const_mul (2 * c)).intervalIntegrable 0 ℓ
    rw [intervalIntegral.integral_add (hint1.sub hint2) intervalIntegrable_const,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at hnn
    have hcℓ : c * ℓ = ∫ t in (0 : ℝ)..ℓ, |deriv f t| := div_mul_cancel₀ _ hℓ.ne'
    have hnn_mul : 0 ≤ ℓ * (∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2) -
        (∫ t in (0 : ℝ)..ℓ, |deriv f t|) ^ 2 := by
      have hmul := mul_nonneg hℓ.le hnn
      have hsimp : ℓ * ((∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2) -
          2 * c * (∫ t in (0 : ℝ)..ℓ, |deriv f t|) + ℓ * c ^ 2) =
          ℓ * (∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2) - (c * ℓ) ^ 2 := by
        rw [← hcℓ]; ring
      rw [hsimp, hcℓ] at hmul
      exact hmul
    linarith
  have hdiff_sq : 4 * (f x - f y) ^ 2 ≤ ℓ * ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 := by
    have h1 : (2 * |f x - f y|) ^ 2 ≤ (∫ t in (0 : ℝ)..ℓ, |deriv f t|) ^ 2 := by
      nlinarith [abs_nonneg (f x - f y)]
    have h2 : (2 * |f x - f y|) ^ 2 = 4 * (f x - f y) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    linarith
  have hint_f2_nn : 0 ≤ ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le fun t _ => sq_nonneg _
  have hint_f'2_nn : 0 ≤ ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le fun t _ => sq_nonneg _
  have hsplit : (∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2)) =
      (∫ t in (0 : ℝ)..ℓ, (f t) ^ 2) + ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 :=
    intervalIntegral.integral_add ((hf_cont.pow 2).intervalIntegrable 0 ℓ)
      ((hf'_cont.pow 2).intervalIntegrable 0 ℓ)
  rw [hsplit]
  have hfx_sq : (f x) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (f x - f y) ^ 2 := by
    nlinarith [sq_nonneg (f x - 2 * f y)]
  have hfy_div : 2 * (f y) ^ 2 ≤ (2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
    linarith
  have hdiff_div : 2 * (f x - f y) ^ 2 ≤ (ℓ / 2) * ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 := by
    linarith
  have hpos1 : 0 ≤ (ℓ / 2) * ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 := mul_nonneg (by linarith) hint_f2_nn
  have hpos2 : 0 ≤ (2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) hℓ.le) hint_f'2_nn
  linarith

end OMA.P_mo_373689

theorem OMA.solution : type_of% @OMA.S_mo_373689.main :=
  OMA.P_mo_373689.solution
