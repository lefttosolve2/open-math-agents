import OMAStatements.S_mse_379511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_379511.main := by
  have key : ∀ n : ℕ, 1 ≤ n → ∏ j ∈ Finset.Icc 2 n, (1 - 2 / ((j : ℝ) * ((j : ℝ) + 1))) = ((n : ℝ) + 2) / (3 * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      norm_num
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      have h1 : (m : ℝ) ≠ 0 := by linarith
      have h2 : (m : ℝ) + 1 ≠ 0 := by linarith
      have h3 : (m : ℝ) + 1 + 1 ≠ 0 := by linarith
      have h4 : (3 : ℝ) * m ≠ 0 := by positivity
      have h5 : (3 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
      first
      | (field_simp; done)
      | (field_simp; ring)
  have hlim : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 3 + 2 / 3 * (1 / (n : ℝ))) ^ 2) Filter.atTop
      (nhds (((1 : ℝ) / 3 + 2 / 3 * 0) ^ 2)) :=
    (tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul (2 / 3))).pow 2
  rw [show ((1 : ℝ) / 3 + 2 / 3 * 0) ^ 2 = 1 / 9 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Finset.prod_pow, key n hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  congr 1
  first
  | (field_simp; done)
  | (field_simp; ring)
