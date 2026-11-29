import OMAStatements.S_mo_56914
import Mathlib

open OMA.S_mo_56914 in
theorem OMA.solution : type_of% @OMA.S_mo_56914.main := by
  intro x y z hx hy hz h1 h2 h3
  set p : ℝ := (z ^ 2 - y ^ 2 - x ^ 2) / (2 * x) with hp
  have hxp : 2 * x * p = z ^ 2 - y ^ 2 - x ^ 2 := by rw [hp]; field_simp
  have hq : 0 < y ^ 2 - p ^ 2 := by
    have e : 4 * x ^ 2 * (y ^ 2 - p ^ 2) = ((x + y) ^ 2 - z ^ 2) * (z ^ 2 - (x - y) ^ 2) := by
      nlinarith [hxp]
    have a1 : 0 < (x + y) ^ 2 - z ^ 2 := by nlinarith
    have a2 : 0 < z ^ 2 - (x - y) ^ 2 := by nlinarith
    have : 0 < 4 * x ^ 2 * (y ^ 2 - p ^ 2) := by rw [e]; positivity
    have hx2 : 0 < 4 * x ^ 2 := by positivity
    exact (pos_iff_pos_of_mul_pos this).mp hx2
  set q : ℝ := Real.sqrt (y ^ 2 - p ^ 2) with hqdef
  have hq2 : q ^ 2 = y ^ 2 - p ^ 2 := Real.sq_sqrt hq.le
  have hqpos : 0 < q := Real.sqrt_pos.mpr hq
  refine ⟨(2/3 * x, 0), (2/3 * p, 2/3 * q), (2/3 * (-x - p), 2/3 * (-q)), ?_, ?_, ?_, ?_⟩
  · simp only []
    intro h
    have : x * q = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  · simp only []
    rw [show (2/3 * x - (2/3 * p + 2/3 * (-x - p)) / 2) ^ 2 + (0 - (2/3 * q + 2/3 * (-q)) / 2) ^ 2 = x ^ 2 by ring]
    exact Real.sqrt_sq hx.le
  · simp only []
    rw [show (2/3 * p - (2/3 * x + 2/3 * (-x - p)) / 2) ^ 2 + (2/3 * q - (0 + 2/3 * (-q)) / 2) ^ 2 = y ^ 2 by nlinarith]
    exact Real.sqrt_sq hy.le
  · simp only []
    rw [show (2/3 * (-x - p) - (2/3 * x + 2/3 * p) / 2) ^ 2 + (2/3 * (-q) - (0 + 2/3 * q) / 2) ^ 2 = z ^ 2 by nlinarith]
    exact Real.sqrt_sq hz.le
