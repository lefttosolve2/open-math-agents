import OMAStatements.S_mo_250647
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x - y) ^ 2) = x ^ 2 - x + 1 / 3 := by
    intro x
    have hfun : (fun y : ℝ => (x - y) ^ 2) = fun y => x ^ 2 - 2 * x * y + y ^ 2 := by
      ext y; ring
    rw [hfun]
    have hi1 : IntervalIntegrable (fun _ : ℝ => x ^ 2) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun y : ℝ => 2 * x * y) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun y : ℝ => y ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
    ring
  simp_rw [hinner]
  have hj1 : IntervalIntegrable (fun x : ℝ => x ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hj2 : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hj3 : IntervalIntegrable (fun _ : ℝ => (1 / 3 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (hj1.sub hj2) hj3,
    intervalIntegral.integral_sub hj1 hj2,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
