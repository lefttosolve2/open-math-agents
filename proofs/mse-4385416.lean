import OMAStatements.S_mse_4385416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4385416.main := by
  have hg : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro n
    induction n with
    | zero =>
      first
      | (simp; done)
      | (rw [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]; simp)
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ih]
      push_cast
      ring
  have hlow : ∀ n : ℕ, 1 ≤ n → 1 / 2 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (k + (n : ℝ) ^ 2) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ((n : ℝ) ^ 2 + n) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (k + (n : ℝ) ^ 2) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkn := (Finset.mem_Icc.mp hk).2
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_le_div_of_nonneg_left hk0 (by linarith [sq_nonneg (n : ℝ)]) (by linarith)
    rw [← Finset.sum_div, hg] at h1
    have e : (n : ℝ) * ((n : ℝ) + 1) / 2 / ((n : ℝ) ^ 2 + n) = 1 / 2 := by
      have h2 : (n : ℝ) ^ 2 + n ≠ 0 := by positivity
      first
      | (field_simp; ring)
      | field_simp
    linarith
  have hup : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (k + (n : ℝ) ^ 2) ≤ 1 / 2 + 1 / (2 * (n : ℝ)) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (k + (n : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact div_le_div_of_nonneg_left hk0 (pow_pos hn' 2) (by linarith)
    rw [← Finset.sum_div, hg] at h1
    have e : (n : ℝ) * ((n : ℝ) + 1) / 2 / (n : ℝ) ^ 2 = 1 / 2 + 1 / (2 * (n : ℝ)) := by
      have h2 : (n : ℝ) ≠ 0 := hn'.ne'
      first
      | (field_simp; ring)
      | field_simp
    linarith
  have h2n : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hU : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (2 * (n : ℝ))) Filter.atTop (nhds (1 / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2n)
  rw [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hlow n hn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hup n hn
