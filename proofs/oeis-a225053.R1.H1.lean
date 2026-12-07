import OMAReductions.R_oeis_a225053_R1
import Mathlib

open OMA.S_oeis_a225053

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := by
  intro z
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have h16 : Real.exp (4 * Real.log 2) = 16 := by
    have h4 : (4:ℝ) * Real.log 2 = ((4:ℕ):ℝ) * Real.log 2 := by norm_num
    rw [h4, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have t1 : tower 1 = Real.exp 1 := by
    show Real.exp (tower 0) = Real.exp 1
    rfl
  have t2 : tower 2 = Real.exp (Real.exp 1) := by
    show Real.exp (tower 1) = Real.exp (Real.exp 1)
    rw [t1]
  have up : Real.exp (Real.exp 1) < 16 := by
    rw [← h16]
    exact Real.exp_lt_exp.mpr (by linarith)
  have lo : 15 < Real.exp (Real.exp 1) := by
    have h := Real.add_one_le_exp (Real.exp 1 - 4 * Real.log 2)
    have e : Real.exp (Real.exp 1) = Real.exp (Real.exp 1 - 4 * Real.log 2) * 16 := by
      rw [← h16, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    linarith
  constructor
  · intro h
    rw [t1] at h
    have a : (2:ℝ) < (z:ℝ) := by linarith
    have b : (z:ℝ) < 3 := by linarith
    have a' : (2:ℤ) < z := by exact_mod_cast a
    have b' : z < 3 := by exact_mod_cast b
    omega
  · intro h
    rw [t2] at h
    have a : (15:ℝ) < (z:ℝ) := by linarith
    have b : (z:ℝ) < 16 := by linarith
    have a' : (15:ℤ) < z := by exact_mod_cast a
    have b' : z < 16 := by exact_mod_cast b
    omega
