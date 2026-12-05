import OMAStatements.S_mo_481899
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  intro C hC
  let e := (C + 1)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  have he0 : e ≠ 0 := ne_of_gt he
  have hprod : e * (C + 1) = 1 := inv_mul_cancel₀ (by linarith)
  have hel : e < 1 := by nlinarith [mul_pos he hC]
  let a := 1 - e
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  let f := fun x : ℝ => max (x - a) 0
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hc2 : Continuous (fun x => (f x)^2) := hc.pow 2
  have left : (∫ x in 0..a, (f x)^2) = 0 := by
    calc
      _ = ∫ x in (0:ℝ)..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha.le] at hx
        simp [f, max_eq_right (sub_nonpos.mpr hx.2)]
      _ = 0 := by simp
  have right : (∫ x in a..1, (f x)^2) = e^3 / 3 := by
    calc
      _ = ∫ x in a..1, (x-a)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha'.le] at hx
        simp [f, max_eq_left (sub_nonneg.mpr hx.1)]
      _ = ∫ x in (a-a)..(1-a), x^2 := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2) a
      _ = e^3 / 3 := by rw [integral_pow]; simp [a]; ring
  have mass : (∫ x in Icc (0:ℝ) 1, (f x)^2) = e^3 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable 0 a) (hc2.intervalIntegrable a 1), left, right, zero_add]
  let k := 3 / e^2
  refine ⟨a, f, fun x => k * f x, ha, ha', fun _ => rfl, hc, fun _ => le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (ContinuousOn.integrableOn_compact isCompact_Icc hc2.continuousOn)
  · rw [mass]; positivity
  · exact Submodule.mem_span_singleton.mpr ⟨k, rfl⟩
  · simp_rw [show ∀ x, f x * (k * f x) = k * (f x)^2 by intro x; ring]
    rw [integral_const_mul, mass]
    simp [k, f, a, max_eq_left he.le]
    field_simp [he0]
  · simp_rw [mul_pow]
    rw [integral_const_mul, mass]
    have hk : k^2 * (e^3 / 3) = 3 / e := by
      dsimp [k]
      field_simp [he0]
    rw [hk, lt_div_iff₀ he]
    nlinarith
