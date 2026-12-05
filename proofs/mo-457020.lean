import OMAStatements.S_mo_457020
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_457020.main := fun k => by
  have hO : (fun x : ℝ => (x - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ]
      (fun r : ℝ => r^(2*k+1)/(1-r^2)) := by
    refine Asymptotics.IsBigO.of_bound (5/2 * 2^(2*k+1)) ?_
    have hev : Set.Ioo (1/2 : ℝ) (3/2) ∈ nhdsWithin (1:ℝ) {1}ᶜ :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx1
    have hx1' : x ≠ 1 := hx1
    have ha : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1')
    have hx0 : 0 < x := by linarith [hx.1]
    have habs : |1 - x^2| = |x - 1| * (1 + x) := by
      have e : 1 - x^2 = -((x - 1) * (1 + x)) := by ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + x)]
    have hpow : (1/2 : ℝ)^(2*k+1) ≤ x^(2*k+1) := pow_le_pow_left₀ (by norm_num) hx.1.le _
    have h2 : (2:ℝ)^(2*k+1) * (1/2 : ℝ)^(2*k+1) = 1 := by
      rw [← mul_pow]
      norm_num
    have h3 : (2:ℝ)^(2*k+1) * (1/2 : ℝ)^(2*k+1) ≤ (2:ℝ)^(2*k+1) * x^(2*k+1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [h2] at h3
    have hC : 1 + x ≤ 5/2 * 2^(2*k+1) * x^(2*k+1) := by nlinarith [hx.2, h3]
    show ‖(x - 1)⁻¹‖ ≤ 5/2 * 2^(2*k+1) * ‖x^(2*k+1)/(1 - x^2)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div, habs, abs_of_pos (pow_pos hx0 _),
      ← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ ha (mul_pos ha (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left hC ha.le]
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO (by norm_num) Set.right_mem_uIcc
