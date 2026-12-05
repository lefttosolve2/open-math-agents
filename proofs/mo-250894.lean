import OMAStatements.S_mo_250894
import Mathlib

/-!
Scaling argument. Fix a smooth bump f (a ContDiffBump), a = ∫ f^2 > 0, b = ∫ (f')^2 ≥ 0.
For L > 0 the function x ↦ f (x / L) has ∫ u^2 = L a and ∫ (u')^2 = b / L, so the inequality
gives L a + b / L ≤ C b / L, i.e. L^2 a + b ≤ C b, which fails for L = C b / a + 1.
-/

open MeasureTheory in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, h⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun x => φ x := ⟨_, rfl⟩
  have hf : ContDiff ℝ ∞ f := by rw [hfdef]; exact φ.contDiff
  have hfc : HasCompactSupport f := by rw [hfdef]; exact φ.hasCompactSupport
  have h0 : f 0 = 1 := by
    rw [hfdef]
    exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  clear hfdef
  set a : ℝ := ∫ x, f x ^ 2 with ha_def
  set b : ℝ := ∫ x, deriv f x ^ 2 with hb_def
  have ha : 0 < a := by
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (hf.continuous.pow 2) (hfc.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
      (fun x => sq_nonneg (f x)) (by simp [h0])
  have hb : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  have key : ∀ L : ℝ, 0 < L → L * a + b / L ≤ C * (b / L) := by
    intro L hL
    have hlin : ContDiff ℝ ∞ (fun x : ℝ => L⁻¹ * x) := contDiff_const.mul contDiff_id
    have hcd : ContDiff ℝ ∞ (fun x => f (L⁻¹ * x)) := hf.comp hlin
    have hcs : HasCompactSupport (fun x => f (L⁻¹ * x)) := by
      have hcs0 := hfc.comp_smul (c := L⁻¹) (inv_ne_zero hL.ne')
      simp only [smul_eq_mul] at hcs0
      exact hcs0
    have hu := h (fun x => f (L⁻¹ * x)) hcd hcs
    have hd : ∀ x, deriv (fun x => f (L⁻¹ * x)) x = L⁻¹ * deriv f (L⁻¹ * x) := by
      intro x
      rw [deriv_comp_mul_left, smul_eq_mul]
    have h1 : ∫ x, f (L⁻¹ * x) ^ 2 = L * a := by
      rw [Measure.integral_comp_inv_mul_left (fun y => f y ^ 2) L, abs_of_pos hL, smul_eq_mul]
    have h2 : ∫ x, deriv (fun x => f (L⁻¹ * x)) x ^ 2 = b / L := by
      simp_rw [hd, mul_pow]
      rw [integral_const_mul, Measure.integral_comp_inv_mul_left (fun y => deriv f y ^ 2) L,
        abs_of_pos hL, smul_eq_mul]
      field_simp
      exact hb_def.symm
    rw [h1, h2] at hu
    exact hu
  set L : ℝ := C * b / a + 1 with hL_def
  have hL1 : 1 ≤ L := by
    have : 0 ≤ C * b / a := by positivity
    linarith
  have hL : 0 < L := by linarith
  have hLa : L * a = C * b + a := by
    rw [hL_def, add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
  have hk := mul_le_mul_of_nonneg_left (key L hL) hL.le
  have hc : L * (b / L) = b := mul_div_cancel₀ b hL.ne'
  have e1 : L * (L * a + b / L) = L * (L * a) + b := by rw [mul_add, hc]
  have e2 : L * (C * (b / L)) = C * b := by rw [mul_left_comm, hc]
  rw [e1, e2] at hk
  have e3 : L * a ≤ L * (L * a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (mul_pos hL ha).le]
  linarith
