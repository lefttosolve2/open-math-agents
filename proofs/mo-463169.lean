import OMAStatements.S_mo_463169
import Mathlib

namespace OMA.B463169

open Real

theorem rp (y : ℝ) : y ^ ((50 : ℝ) / 2) = y ^ (25 : ℕ) := by
  have : (50 : ℝ) / 2 = ((25 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]

theorem cont_g : Continuous (fun x : ℝ => (17 / 16 + cos x / 2) ^ 25 * |sin x|) := by
  fun_prop

theorem hasD' (x : ℝ) :
    HasDerivAt (fun x : ℝ => (17 / 16 + cos x / 2) ^ 26 / 13)
      ((17 / 16 + cos x / 2) ^ 25 * (-sin x)) x := by
  have hB : HasDerivAt (fun x : ℝ => 17 / 16 + cos x / 2) (-sin x / 2) x :=
    ((Real.hasDerivAt_cos x).div_const 2).const_add (17 / 16)
  have h2 := (hB.pow 26).div_const 13
  exact h2.congr_deriv (by norm_num <;> ring)

theorem hasD (x : ℝ) :
    HasDerivAt (-(fun x : ℝ => (17 / 16 + cos x / 2) ^ 26 / 13))
      ((17 / 16 + cos x / 2) ^ 25 * sin x) x :=
  (hasD' x).neg.congr_deriv (by ring)

theorem upper_int :
    (∫ x in (-π)..π, (17 / 16 + cos x / 2) ^ 25 * |sin x|) =
      2 * (((25 : ℝ) / 16) ^ 26 - ((9 : ℝ) / 16) ^ 26) / 13 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (cont_g.intervalIntegrable _ _) (cont_g.intervalIntegrable _ _)]
  have e1 : (∫ x in (-π)..0, (17 / 16 + cos x / 2) ^ 25 * |sin x|) =
      ∫ x in (-π)..0, (17 / 16 + cos x / 2) ^ 25 * (-sin x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    have : sin x ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1
    simp only [abs_of_nonpos this]
  have e2 : (∫ x in (0 : ℝ)..π, (17 / 16 + cos x / 2) ^ 25 * |sin x|) =
      ∫ x in (0 : ℝ)..π, (17 / 16 + cos x / 2) ^ 25 * sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le pi_pos.le] at hx
    have : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    simp only [abs_of_nonneg this]
  rw [e1, e2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasD' x) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasD x) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Pi.neg_apply, cos_neg, cos_pi, cos_zero]
  norm_num

end OMA.B463169

open OMA.S_mo_463169 OMA.B463169 Real in
theorem OMA.solution : type_of% @OMA.S_mo_463169.main := by
  intro h
  have h1 := h 50 (1 / 4) (by norm_num) ⟨by norm_num, by norm_num⟩ π
  unfold f at h1
  have eU : (∫ x in (-π)..π, (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π / 2) - 50 * (1 / 4) * cos (π / 2)|) =
      52 * (2 * (((25 : ℝ) / 16) ^ 26 - ((9 : ℝ) / 16) ^ 26) / 13) := by
    rw [← upper_int, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [rp, cos_add_pi_div_two, cos_pi_div_two]
    have : (2 + 50 : ℝ) * -sin x - 50 * (1 / 4) * 0 = -(52 * sin x) := by ring
    rw [this, abs_neg, abs_mul]
    have : (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) = 17 / 16 + cos x / 2 := by ring
    rw [this]
    norm_num
    ring
  have gcont : Continuous (fun x : ℝ => (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π|) := by
    simp only [rp]
    fun_prop
  have gnn : ∀ x : ℝ, 0 ≤ (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π| := by
    intro x
    rw [rp]
    have : 0 ≤ 1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x := by
      nlinarith [neg_one_le_cos x]
    positivity
  have hmono : (∫ x in (-(1 / 3 : ℝ))..(1 / 3), (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π|) ≤
      ∫ x in (-π)..π, (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π| := by
    have h3 : (3 : ℝ) < π := pi_gt_three
    apply intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
    · exact Filter.Eventually.of_forall gnn
    · exact gcont.intervalIntegrable _ _
  have hlow : (2 / 3 : ℝ) * ((17 / 16 + 17 / 36) ^ 25 * (52 * (17 / 18) - 25 / 2)) ≤
      ∫ x in (-(1 / 3 : ℝ))..(1 / 3), (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
      |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π| := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ : ℝ => ((17 / 16 + 17 / 36 : ℝ) ^ 25 * (52 * (17 / 18) - 25 / 2)))
      (g := fun x : ℝ => (1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x) ^ ((50 : ℝ) / 2) *
        |(2 + 50) * cos (x + π) - 50 * (1 / 4) * cos π|)
      (a := -(1 / 3)) (b := 1 / 3) (by norm_num) intervalIntegrable_const
      (gcont.intervalIntegrable _ _) (by
        intro x hx
        simp only [rp, cos_add_pi, cos_pi]
        have hc : 17 / 18 ≤ cos x := by
          have := one_sub_sq_div_two_le_cos (x := x)
          nlinarith [hx.1, hx.2]
        have hB : (17 / 16 + 17 / 36 : ℝ) ≤ 1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x := by
          nlinarith
        have hA : (52 * (17 / 18) - 25 / 2 : ℝ) ≤ |(2 + 50) * -cos x - 50 * (1 / 4) * -1| := by
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          nlinarith
        apply mul_le_mul (pow_le_pow_left₀ (by norm_num) hB 25) hA (by norm_num)
        have : 0 ≤ 1 + (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * cos x := by nlinarith
        positivity)
    refine le_trans (le_of_eq ?_) this
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [eU] at h1
  have : (2 / 3 : ℝ) * ((17 / 16 + 17 / 36) ^ 25 * (52 * (17 / 18) - 25 / 2)) >
      52 * (2 * (((25 : ℝ) / 16) ^ 26 - ((9 : ℝ) / 16) ^ 26) / 13) := by norm_num
  linarith
