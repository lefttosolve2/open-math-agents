import OMAStatements.S_mo_63593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  intro a b
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun f hf => hf.intervalIntegrable _ _
  have h1 : ∫ t in (0 : ℝ)..1, (a ^ 2 * t ^ 2 + 2 * a * b * t + b ^ 2) =
      (∫ t in (0 : ℝ)..1, (a ^ 2 * t ^ 2 + 2 * a * b * t)) + ∫ _t in (0 : ℝ)..1, b ^ 2 :=
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))
  have h2 : ∫ t in (0 : ℝ)..1, (a ^ 2 * t ^ 2 + 2 * a * b * t) =
      (∫ t in (0 : ℝ)..1, a ^ 2 * t ^ 2) + ∫ t in (0 : ℝ)..1, 2 * a * b * t :=
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))
  have h3 : ∫ t in (0 : ℝ)..1, a ^ 2 * t ^ 2 = a ^ 2 * ∫ t in (0 : ℝ)..1, t ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have h4 : ∫ t in (0 : ℝ)..1, 2 * a * b * t = 2 * a * b * ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_const_mul _ _
  have h5 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have h6 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    rw [integral_id]
    norm_num
  have h7 : ∫ _t in (0 : ℝ)..1, b ^ 2 = b ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp
  have e : (fun t : ℝ => (a * t + b) ^ 2) = fun t => a ^ 2 * t ^ 2 + 2 * a * b * t + b ^ 2 := by
    funext t
    ring
  rw [e, h1, h2, h3, h4, h5, h6, h7]
  nlinarith [sq_nonneg a]
