import OMAStatements.S_mse_2877289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2877289.main := by
  intro k a x hk ha h1 hrec n hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h1]
    congr 1
    field_simp
    ring
  | succ m hm ih =>
    rw [hrec m hm, ih]
    have e : a / a ^ ((1 - (-1 / (k : ℝ)) ^ m) / ((k : ℝ) + 1)) = a ^ (1 - (1 - (-1 / (k : ℝ)) ^ m) / ((k : ℝ) + 1)) := by
      rw [Real.rpow_sub ha, Real.rpow_one]
    rw [e, ← Real.rpow_mul ha.le]
    congr 1
    rw [pow_succ]
    field_simp
    ring
