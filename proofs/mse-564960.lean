import OMAStatements.S_mse_564960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_564960.main := by
  have s3 : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 3 = ((n : ℝ) * (n + 1) / 2) ^ 2 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have s1 : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hn0 : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, 2 / (n : ℝ) * ((3 * (i : ℝ) / n) ^ 3 + 5 * (i : ℝ) / n + 2) =
      27 / 2 * (1 + 1 / (n : ℝ)) ^ 2 + 5 * (1 + 1 / (n : ℝ)) + 4 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have e : ∀ i ∈ Finset.Icc 1 n, 2 / (n : ℝ) * ((3 * (i : ℝ) / n) ^ 3 + 5 * (i : ℝ) / n + 2) =
        54 / (n : ℝ) ^ 4 * (i : ℝ) ^ 3 + 10 / (n : ℝ) ^ 2 * (i : ℝ) + 4 / (n : ℝ) := by
      intro i _
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, s3, s1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hlim : Filter.Tendsto (fun n : ℕ => 27 / 2 * (1 + 1 / (n : ℝ)) ^ 2 + 5 * (1 + 1 / (n : ℝ)) + 4) Filter.atTop
      (nhds (27 / 2 * (1 + 0) ^ 2 + 5 * (1 + 0) + 4)) :=
    ((((tendsto_const_nhds.add h1).pow 2).const_mul _).add ((tendsto_const_nhds.add h1).const_mul _)).add
      tendsto_const_nhds
  rw [show (27 : ℝ) / 2 * (1 + 0) ^ 2 + 5 * (1 + 0) + 4 = 45 / 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [hn0 n hn]
