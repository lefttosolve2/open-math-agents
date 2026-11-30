import OMAStatements.S_mo_428296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428296.main := by
  intro a ha0 hae
  have hmono : StrictMonoOn (fun z : ℝ => z * Real.exp z) (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    calc x * Real.exp x ≤ x * Real.exp y :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hx
      _ < y * Real.exp y := mul_lt_mul_of_pos_right hxy (Real.exp_pos y)
  have hcont : Continuous (fun z : ℝ => z * Real.exp z) := by fun_prop
  obtain ⟨w, hw, hwa⟩ : ∃ w ∈ Set.Ioo (0 : ℝ) 1, w * Real.exp w = a := by
    have := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    have hin : a ∈ Set.Ioo ((fun z : ℝ => z * Real.exp z) 0) ((fun z : ℝ => z * Real.exp z) 1) := by
      simp only [zero_mul, one_mul]
      exact ⟨ha0, hae⟩
    obtain ⟨w, hw, hwa⟩ := this hin
    exact ⟨w, hw, hwa⟩
  have hpos : ∀ z : ℝ, z * Real.exp z = a → 0 < z := by
    intro z hz
    by_contra h
    push Not at h
    have : z * Real.exp z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos z).le
    linarith
  have hwexp : a * Real.exp (-w) = w := by
    rw [← hwa, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsign1 : ∀ x ∈ Set.Icc 0 w, 0 ≤ a * Real.exp (-x) - x := by
    intro x hx
    have h1 : x * Real.exp x ≤ a := by
      rw [← hwa]; exact hmono.monotoneOn hx.1 (hw.1.le : (0:ℝ) ≤ w) hx.2
    have : x ≤ a * Real.exp (-x) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    linarith
  have hsign2 : ∀ x ∈ Set.Icc w 1, a * Real.exp (-x) - x ≤ 0 := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_trans hw.1.le hx.1
    have h1 : a ≤ x * Real.exp x := by
      rw [← hwa]; exact hmono.monotoneOn (hw.1.le : (0:ℝ) ≤ w) hx0 hx.1
    have : a * Real.exp (-x) ≤ x := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    linarith
  refine ⟨w, hw, hwa, ?_, ?_⟩
  · intro z hz
    have hz0 := hpos z hz
    exact hmono.injOn (Set.mem_Ici.mpr hz0.le) (Set.mem_Ici.mpr hw.1.le) (hz.trans hwa.symm)
  · have hc : Continuous (fun x : ℝ => max (a * Real.exp (-x) - x) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := w)
      (hc.intervalIntegrable 0 w) (hc.intervalIntegrable w 1)]
    have e1 : ∫ x in (0:ℝ)..w, max (a * Real.exp (-x) - x) 0 =
        ∫ x in (0:ℝ)..w, (a * Real.exp (-x) - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hw.1.le] at hx
      exact max_eq_left (hsign1 x hx)
    have e2 : ∫ x in w..(1:ℝ), max (a * Real.exp (-x) - x) 0 = ∫ x in w..(1:ℝ), (0:ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hw.2.le] at hx
      exact max_eq_right (hsign2 x hx)
    rw [e1, e2, intervalIntegral.integral_zero, add_zero]
    have hF : ∀ x ∈ Set.uIcc 0 w, HasDerivAt (fun x : ℝ => -a * Real.exp (-x) - x ^ 2 / 2)
        (a * Real.exp (-x) - x) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_neg x).exp
      have h2 := (h1.const_mul (-a)).sub ((hasDerivAt_pow 2 x).div_const 2)
      refine h2.congr_deriv ?_
      norm_num
      try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => a * Real.exp (-x) - x).intervalIntegrable 0 w)]
    simp only [neg_zero, Real.exp_zero]
    rw [show -a * Real.exp (-w) = -(a * Real.exp (-w)) by ring, hwexp]
    ring
