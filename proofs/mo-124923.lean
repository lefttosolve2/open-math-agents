import OMAStatements.S_mo_124923
import Mathlib

open OMA.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : e0 0 = 1 := by
    unfold e0
    rw [tsum_geometric_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1)]
    norm_num
  have hx' : e0 x = (1-x)⁻¹ := tsum_geometric_of_abs_lt_one hx
  have h := hasProd_single (f := fun i : ℕ => e0 (x * (0 : ℝ)^i)) 0 (by
    intro i hi
    simp [zero_pow hi, h0])
  simpa only [pow_zero, mul_one, hx'] using h