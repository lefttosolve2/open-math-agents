import OMAStatements.S_mse_3477106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3477106.main := by
  intro t ht
  set r := Real.exp (-t) with hr
  have r0 : 0 ≤ r := (Real.exp_pos _).le
  have rpos : r ≠ 0 := (Real.exp_pos _).ne'
  have r1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one r0 r1).mul_left r
  have e : ∀ n : ℕ, Real.exp (-((n : ℝ) + 1) * t) = r * r ^ n := by
    intro n
    rw [← pow_succ', hr, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have het : Real.exp t * r = 1 := by
    rw [hr, ← Real.exp_add]
    simp
  have e1 : 1 - r = r * (Real.exp t - 1) := by linear_combination -het
  have val : r * (1 - r)⁻¹ = 1 / (Real.exp t - 1) := by
    rw [e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ rpos, one_mul, one_div]
  have hf : (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * t)) = fun n => r * r ^ n := funext e
  rw [hf, ← val]
  exact h
