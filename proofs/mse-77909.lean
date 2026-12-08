import OMAStatements.S_mse_77909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_77909.main := by
  have hlow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + k) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + n) ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + k) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact div_le_div_of_nonneg_left hn'.le (by nlinarith) (by linarith)
    have h2 : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + n) = (n : ℝ) / ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h4 : (n : ℝ) ^ 2 + n ≠ 0 := by positivity
      first
      | (field_simp; ring)
      | field_simp
    linarith
  have hup : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + k) ≤ 1 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + k) ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact div_le_div_of_nonneg_left hn'.le (by positivity) (by linarith)
    have h2 : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / (n : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      have h3 : (n : ℝ) ≠ 0 := hn'.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ)) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hlow n hn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hup n hn
