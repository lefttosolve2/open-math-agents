import OMAStatements.S_mse_296792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_296792.main := by
  intro a h
  rw [← summable_nat_add_iff 1]
  have h1 : Summable (fun n : ℕ => a (n + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ => a n ^ 2 * (n : ℝ) ^ 2) 1).mpr h
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) ((h1.add h2).div_const 2)
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  show |a (n + 1)| ≤ (a (n + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 1 / ((n + 1 : ℕ) : ℝ) ^ 2) / 2
  generalize ((n + 1 : ℕ) : ℝ) = t at hp ⊢
  generalize a (n + 1) = x
  have h0 : 0 ≤ (|x| * t - 1 / t) ^ 2 := sq_nonneg _
  have e1 : (|x| * t) * (1 / t) = |x| := by
    rw [mul_assoc, mul_one_div_cancel hp.ne', mul_one]
  have e2 : (1 / t) ^ 2 = 1 / t ^ 2 := by rw [one_div_pow]
  have e3 : (|x| * t - 1 / t) ^ 2 = (|x| * t) ^ 2 - 2 * ((|x| * t) * (1 / t)) + (1 / t) ^ 2 := by ring
  rw [e3, e1, e2, mul_pow, sq_abs] at h0
  linarith
