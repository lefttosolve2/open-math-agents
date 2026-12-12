import OMAStatements.S_mse_631792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_631792.main := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) ≤ (Real.exp (1 / ((m : ℝ) + 1))) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m : ℝ) + 1))]) _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [mul_one_div_cancel hx.ne']
  have h2 := Real.exp_one_lt_d9
  have h3 : ((m : ℝ) + 1 + 1) ^ (m + 1) = ((m : ℝ) + 1) ^ (m + 1) * (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) := by
    rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hx.ne']
  have key : ((m : ℝ) + 1 + 1) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) * ((m : ℝ) + 1 + 1) := by
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have keyN : (m + 1 + 1) ^ (m + 1) ≤ (m + 1) ^ (m + 1) * (m + 1 + 1) := by exact_mod_cast key
  rw [pow_succ] at keyN
  exact Nat.le_of_mul_le_mul_right keyN (by omega)
