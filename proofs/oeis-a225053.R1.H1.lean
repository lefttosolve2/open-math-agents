import OMAReductions.R_oeis_a225053_R1

-- Step oeis-a225053.R1.H1: e and e^e are not integers.
-- Credit: @GoodBadBitcoin
-- 2 < e < 3 and 15 < e^e < 16. For e^e write e^e = e^2 * exp (e - 2) and bound exp near 0.718
-- by partial sums of the exponential series, using Mathlib's nine-decimal bounds for e.

open Real OMA.S_oeis_a225053

theorem OMA.aux_lower : (15 : ℝ) < exp (exp 1) := by
  have e1 := exp_one_gt_d9
  have h : exp ((1 : ℝ) + 1 + 0.718) < exp (exp 1) := exp_lt_exp.mpr (by linarith)
  rw [exp_add, exp_add] at h
  have s := sum_le_exp_of_nonneg (x := (0.718 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at s
  have a : (7.38 : ℝ) < exp 1 * exp 1 := by nlinarith
  have b : (2.03 : ℝ) < exp 0.718 := by
    have : (0.718 : ℝ) = 359 / 500 := by norm_num
    rw [this]
    linarith
  nlinarith

theorem OMA.aux_upper : exp (exp 1) < (16 : ℝ) := by
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have h : exp (exp 1) < exp ((1 : ℝ) + 1 + 0.72) := exp_lt_exp.mpr (by linarith)
  rw [exp_add, exp_add] at h
  have s := exp_bound' (x := (0.72 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at s
  have a : exp 1 * exp 1 < (7.39 : ℝ) := by nlinarith
  have b : exp 0.72 < (2.06 : ℝ) := by
    have : (0.72 : ℝ) = 18 / 25 := by norm_num
    rw [this]
    linarith
  have pos : (0 : ℝ) < exp 0.72 := exp_pos _
  nlinarith

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := by
  intro z
  have t1 : tower 1 = exp 1 := by simp [tower]
  have t2 : tower 2 = exp (exp 1) := by simp [tower]
  constructor
  · rw [t1]
    intro h
    have h2 : ((2 : ℤ) : ℝ) < z := by rw [← h]; exact_mod_cast exp_one_gt_two
    have h3 : (z : ℝ) < ((3 : ℤ) : ℝ) := by rw [← h]; exact_mod_cast exp_one_lt_three
    have := Int.cast_lt.mp h2
    have := Int.cast_lt.mp h3
    omega
  · rw [t2]
    intro h
    have h2 : ((15 : ℤ) : ℝ) < z := by rw [← h]; exact_mod_cast OMA.aux_lower
    have h3 : (z : ℝ) < ((16 : ℤ) : ℝ) := by rw [← h]; exact_mod_cast OMA.aux_upper
    have := Int.cast_lt.mp h2
    have := Int.cast_lt.mp h3
    omega
