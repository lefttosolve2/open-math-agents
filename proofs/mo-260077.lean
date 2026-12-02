import OMAStatements.S_mo_260077
import Mathlib

lemma w249_sinInt (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.sin (c * Real.pi * t) =
      (Real.cos (c * Real.pi * a) - Real.cos (c * Real.pi * b)) / (c * Real.pi) := by
  have hcp : c * Real.pi ≠ 0 := mul_ne_zero hc Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hcp, integral_sin]
  simp only [smul_eq_mul]
  field_simp

lemma w249_cont (c : ℝ) : Continuous fun t : ℝ => Real.sin (c * Real.pi * t) := by
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_260077.main := by
  refine ⟨-1/4, 0, ?_⟩
  have h3 : ∀ t : ℝ, Real.sin (6 * Real.pi * t) =
      3 * Real.sin (2 * Real.pi * t) - 4 * Real.sin (2 * Real.pi * t) ^ 3 := by
    intro t
    rw [← Real.sin_three_mul]; ring_nf
  have hA : ∀ t ∈ Set.uIcc (0:ℝ) (1/2),
      |Real.sin (2 * Real.pi * t) + -1/4 * Real.sin (6 * Real.pi * t) + 0 * Real.sin (10 * Real.pi * t)|
        = Real.sin (2 * Real.pi * t) - 1/4 * Real.sin (6 * Real.pi * t) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hs : 0 ≤ Real.sin (2 * Real.pi * t) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · nlinarith [Real.pi_pos, ht.1]
      · nlinarith [Real.pi_pos, ht.2]
    rw [abs_of_nonneg]
    · ring
    · rw [h3]; nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t)), pow_two_nonneg (Real.sin (2 * Real.pi * t)),
        mul_nonneg hs (sq_nonneg (Real.sin (2 * Real.pi * t)))]
  have hB : ∀ t ∈ Set.uIcc (1/2:ℝ) 1,
      |Real.sin (2 * Real.pi * t) + -1/4 * Real.sin (6 * Real.pi * t) + 0 * Real.sin (10 * Real.pi * t)|
        = -(Real.sin (2 * Real.pi * t) - 1/4 * Real.sin (6 * Real.pi * t)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hs : Real.sin (2 * Real.pi * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
      · nlinarith [Real.pi_pos, ht.2]
      · nlinarith [Real.pi_pos, ht.1]
    rw [abs_of_nonpos]
    · ring
    · rw [h3]; nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t)),
        mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg (Real.sin (2 * Real.pi * t)))]
  have hA' : ∀ t ∈ Set.uIcc (0:ℝ) (1/2), |Real.sin (2 * Real.pi * t)| = Real.sin (2 * Real.pi * t) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos, ht.1]
    · nlinarith [Real.pi_pos, ht.2]
  have hB' : ∀ t ∈ Set.uIcc (1/2:ℝ) 1, |Real.sin (2 * Real.pi * t)| = -Real.sin (2 * Real.pi * t) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    apply abs_of_nonpos
    rw [← Real.sin_sub_two_pi]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
    · nlinarith [Real.pi_pos, ht.2]
    · nlinarith [Real.pi_pos, ht.1]
  have hc1 : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => Real.sin (c * Real.pi * t)) MeasureTheory.volume (0:ℝ) (1/2) :=
    fun c => (w249_cont c).intervalIntegrable _ _
  have hc2 : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => Real.sin (c * Real.pi * t)) MeasureTheory.volume (1/2:ℝ) 1 :=
    fun c => (w249_cont c).intervalIntegrable _ _
  have hfc : Continuous fun t : ℝ =>
      |Real.sin (2 * Real.pi * t) + -1/4 * Real.sin (6 * Real.pi * t) + 0 * Real.sin (10 * Real.pi * t)| := by
    fun_prop
  have hgc : Continuous fun t : ℝ => |Real.sin (2 * Real.pi * t)| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/2) (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1/2) (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _),
    intervalIntegral.integral_congr hA, intervalIntegral.integral_congr hB,
    intervalIntegral.integral_congr hA', intervalIntegral.integral_congr hB']
  simp only [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_sub (hc1 2) ((hc1 6).const_mul _),
    intervalIntegral.integral_sub (hc2 2) ((hc2 6).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [w249_sinInt 2 _ _ (by norm_num), w249_sinInt 6 _ _ (by norm_num), w249_sinInt 2 _ _ (by norm_num),
    w249_sinInt 6 _ _ (by norm_num)]
  have e1 : Real.cos (2 * Real.pi * (1/2)) = -1 := by
    rw [show 2 * Real.pi * (1/2) = Real.pi by ring]; simp
  have e2 : Real.cos (2 * Real.pi * 1) = 1 := by
    rw [show 2 * Real.pi * 1 = ((2:ℕ):ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]; norm_num
  have e3 : Real.cos (6 * Real.pi * (1/2)) = -1 := by
    rw [show 6 * Real.pi * (1/2) = ((3:ℕ):ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]; norm_num
  have e4 : Real.cos (6 * Real.pi * 1) = 1 := by
    rw [show 6 * Real.pi * 1 = ((6:ℕ):ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]; norm_num
  simp only [mul_zero, Real.cos_zero, e1, e2, e3, e4]
  have hp := Real.pi_pos
  rw [← sub_pos]
  field_simp
  ring_nf
  positivity
