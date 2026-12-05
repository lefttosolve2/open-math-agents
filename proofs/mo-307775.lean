import OMAStatements.S_mo_307775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨w, hw, hMw, hper⟩ : ∃ w : ℝ, 0 < w ∧ M < w / 2 ∧
      ∀ t : ℝ, w * (t + 1) = w * t + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    refine ⟨2 * Real.pi * ((N : ℝ) + 1), by positivity, ?_, ?_⟩
    · nlinarith [mul_pos (sub_pos.mpr hpi) (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
    · intro t
      push_cast
      ring
  have hdx : deriv (fun t : ℝ => 1 / 2 + 1 / 2 * Real.cos (w * t)) =
      fun t => -(w / 2) * Real.sin (w * t) := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 1 / 2 + 1 / 2 * Real.cos (w * t))
        (1 / 2 * (-Real.sin (w * t) * (w * 1))) t :=
      (((Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul
        (1 / 2)).const_add (1 / 2)
    rw [h.deriv]
    ring
  have hdy : deriv (fun t : ℝ => 1 / 2 + 1 / 2 * Real.sin (w * t)) =
      fun t => w / 2 * Real.cos (w * t) := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 1 / 2 + 1 / 2 * Real.sin (w * t))
        (1 / 2 * (Real.cos (w * t) * (w * 1))) t :=
      (((Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul
        (1 / 2)).const_add (1 / 2)
    rw [h.deriv]
    ring
  have hddx : ∀ t : ℝ, deriv (fun t : ℝ => -(w / 2) * Real.sin (w * t)) t =
      -(w / 2) * w * Real.cos (w * t) := by
    intro t
    have h : HasDerivAt (fun t : ℝ => -(w / 2) * Real.sin (w * t))
        (-(w / 2) * (Real.cos (w * t) * (w * 1))) t :=
      ((Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul (-(w / 2))
    rw [h.deriv]
    ring
  have hddy : ∀ t : ℝ, deriv (fun t : ℝ => w / 2 * Real.cos (w * t)) t =
      -(w / 2) * w * Real.sin (w * t) := by
    intro t
    have h : HasDerivAt (fun t : ℝ => w / 2 * Real.cos (w * t))
        (w / 2 * (-Real.sin (w * t) * (w * 1))) t :=
      ((Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul (w / 2)
    rw [h.deriv]
    ring
  have hspeed : ∀ t : ℝ,
      OMA.S_mo_307775.speed (fun t : ℝ => 1 / 2 + 1 / 2 * Real.cos (w * t))
        (fun t : ℝ => 1 / 2 + 1 / 2 * Real.sin (w * t)) t = w / 2 := by
    intro t
    unfold OMA.S_mo_307775.speed
    rw [hdx, hdy]
    have h : (-(w / 2) * Real.sin (w * t)) ^ 2 + (w / 2 * Real.cos (w * t)) ^ 2 =
        (w / 2) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (w * t)
      linear_combination (w / 2) ^ 2 * h1
    beta_reduce
    rw [h, Real.sqrt_sq (by linarith)]
  refine ⟨fun t => 1 / 2 + 1 / 2 * Real.cos (w * t), fun t => 1 / 2 + 1 / 2 * Real.sin (w * t),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · intro k
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · intro t
    show 1 / 2 + 1 / 2 * Real.cos (w * (t + 1)) = 1 / 2 + 1 / 2 * Real.cos (w * t)
    rw [hper t, Real.cos_add_nat_mul_two_pi]
  · intro t
    show 1 / 2 + 1 / 2 * Real.sin (w * (t + 1)) = 1 / 2 + 1 / 2 * Real.sin (w * t)
    rw [hper t, Real.sin_add_nat_mul_two_pi]
  · intro t _
    have hc1 := Real.neg_one_le_cos (w * t)
    have hc2 := Real.cos_le_one (w * t)
    have hs1 := Real.neg_one_le_sin (w * t)
    have hs2 := Real.sin_le_one (w * t)
    refine ⟨?_, ?_, ?_⟩
    · show (1 / 2 + 1 / 2 * Real.cos (w * t)) ∈ Set.Icc (0 : ℝ) 1
      exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · show (1 / 2 + 1 / 2 * Real.sin (w * t)) ∈ Set.Icc (0 : ℝ) 1
      exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · rw [hspeed t]
      exact hMw
  · intro t
    unfold OMA.S_mo_307775.curvature
    rw [hspeed t, hdx, hdy]
    beta_reduce
    rw [hddx t, hddy t]
    have h : (-(w / 2) * Real.sin (w * t)) * (-(w / 2) * w * Real.sin (w * t)) -
        (w / 2 * Real.cos (w * t)) * (-(w / 2) * w * Real.cos (w * t)) = (w / 2) ^ 2 * w := by
      have h1 := Real.sin_sq_add_cos_sq (w * t)
      linear_combination (w / 2) ^ 2 * w * h1
    rw [h, abs_of_pos (by positivity), div_eq_iff (by positivity)]
    ring
