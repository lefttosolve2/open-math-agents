import OMAStatements.S_mse_761412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_761412.main := by
  have hE := Real.exp_pos 1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have := Real.exp_one_gt_d9
    simp only [Nat.cast_one, Nat.factorial_one, pow_one]
    rw [div_lt_one hE]
    norm_num
    linarith
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hr : (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp 1 := by
      have h1 : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
        have e : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 := by
          rw [div_add_one hk1.ne']
          ring
        rw [e]
        exact Real.add_one_le_exp _
      calc (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            exact mul_one_div_cancel hk1.ne'
    have e1 : (((k : ℝ) + 1 + 1) / Real.exp 1) ^ (k + 1) =
        (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) * (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ^ (k + 1) := by
      rw [← mul_pow]
      congr 1
      first | (field_simp; ring) | field_simp
    have e2 : (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) * Real.exp 1 = (((k : ℝ) + 1) / Real.exp 1) ^ k * ((k : ℝ) + 1) := by
      rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hE.ne']
    calc (((k : ℝ) + 1 + 1) / Real.exp 1) ^ (k + 1)
        = (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) * (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ^ (k + 1) := e1
      _ ≤ (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) * Real.exp 1 := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (((k : ℝ) + 1) / Real.exp 1) ^ k * ((k : ℝ) + 1) := e2
      _ < (Nat.factorial k : ℝ) * ((k : ℝ) + 1) := mul_lt_mul_of_pos_right ih hk1
      _ = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by ring
