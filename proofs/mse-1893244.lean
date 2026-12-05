import OMAStatements.S_mse_1893244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1893244.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hnpos]
    exact hn'
  have e1 : 1 / Real.exp 1 = Real.exp (-1) := by rw [Real.exp_neg, one_div]
  constructor
  · have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / n)) := by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    calc (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-(1 / n)) ^ n := pow_le_pow_left₀ h0 h1 n
      _ = 1 / Real.exp 1 := by rw [← Real.exp_nat_mul, e1, mul_neg, mul_one_div_cancel hnpos.ne']
  · rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simp only [Nat.sub_self, pow_zero]
      rw [div_le_one (Real.exp_pos 1)]
      exact Real.one_le_exp (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmpos : (0 : ℝ) < m := by linarith
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
      simp only [Nat.add_sub_cancel]
      push_cast
      have e2 : 1 - 1 / ((m : ℝ) + 1) = 1 / (1 + 1 / m) := by field_simp <;> ring
      rw [e2, div_pow, one_pow, e1, le_div_iff₀ (by positivity)]
      have h3 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / m) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hm0]
      calc Real.exp (-1) * (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) * Real.exp 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
