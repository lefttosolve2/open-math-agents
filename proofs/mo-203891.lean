import OMAStatements.S_mo_203891
import Mathlib

open OMA.S_mo_203891 in
theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  have dx : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have dy : deriv (fun _ : ℂ => t) s = 0 := by simp
  have dz : deriv (id : ℂ → ℂ) s = 1 := by simp
  simp only [stretch, dx, dy, dz, id]
  have e1 : s ^ 2 * 0 - t * (2 * s) = -(2 * t * s) := by ring
  have e2 : s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) := by ring
  have e3 : t * 1 - s * 0 = t := by ring
  rw [e1, e2, e3, norm_neg, norm_neg]
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  set u := ‖s‖
  set v := ‖t‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 < v := norm_pos_iff.2 ht0
  have hD : 0 < ((u ^ 2) ^ 2 + v ^ 2 + u ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ hD]
  have hv1 : v ^ 4 ≤ v ^ 2 := by nlinarith [pow_le_one₀ hv0.le ht (n := 2)]
  have hP : ((u ^ 2) ^ 2 + v ^ 2 + u ^ 2) ^ 2 ≤ 2 * (u ^ 2 * (1 + u ^ 2)) ^ 2 + 2 * v ^ 4 := by
    nlinarith [sq_nonneg (u ^ 2 * (1 + u ^ 2) - v ^ 2)]
  have h1 : 0 ≤ u ^ 2 * v ^ 2 := by positivity
  have h2 : (1 : ℝ) ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ v ^ 2), sq_nonneg (u ^ 2 * (1 + u ^ 2))]
