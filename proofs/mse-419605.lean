import OMAStatements.S_mse_419605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_419605.main := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hterm : ∀ k : ℕ, 1 / (2 ^ k * Real.exp ((k : ℝ) - 2)) = Real.exp 1 ^ 2 * (1 / (2 * Real.exp 1)) ^ k := by
    intro k
    have hk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [Real.exp_sub, hk, h2, div_pow, one_pow, mul_pow]
    have he' : Real.exp 1 ≠ 0 := he.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hr : HasSum (fun k : ℕ => (1 / (2 * Real.exp 1)) ^ k) (1 - 1 / (2 * Real.exp 1))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have hm := hr.mul_left (Real.exp 1 ^ 2)
  rw [show (fun k : ℕ => 1 / (2 ^ k * Real.exp ((k : ℝ) - 2))) = fun k : ℕ => Real.exp 1 ^ 2 * (1 / (2 * Real.exp 1)) ^ k from funext hterm]
  have he' : Real.exp 1 ≠ 0 := he.ne'
  have hd : 2 * Real.exp 1 - 1 ≠ 0 := by linarith
  have hv : 2 * Real.exp 1 ^ 3 / (2 * Real.exp 1 - 1) = Real.exp 1 ^ 2 * (1 - 1 / (2 * Real.exp 1))⁻¹ := by
    rw [one_sub_div (by positivity : 2 * Real.exp 1 ≠ 0), inv_div]
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [hv]
  exact hm
