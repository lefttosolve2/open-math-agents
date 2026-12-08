import OMAStatements.S_mse_350580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_350580.main := by
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
    intro x hx
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 1)
    have hp : 0 < Real.sqrt (x + 1) + Real.sqrt x :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
    rw [eq_div_iff hp.ne']
    have h3 : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
        = Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
    rw [h3, h1, h2]
    ring
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
  · exact div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) n.cast_nonneg
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, div_zero]
      positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
    have hr : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr, e (n : ℝ) n.cast_nonneg, div_div]
    have hA : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt n :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
    rw [one_div_le_one_div (mul_pos hA hn') (mul_pos hn' hs)]
    nlinarith [mul_nonneg hn'.le (Real.sqrt_nonneg ((n : ℝ) + 1))]
