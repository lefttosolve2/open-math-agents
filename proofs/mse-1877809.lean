import OMAStatements.S_mse_1877809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1877809.main := by
  have hl : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt (1 + 1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).add tendsto_one_div_atTop_nhds_zero_nat)
    have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (1 + 1 / (n : ℝ))) Filter.atTop (nhds (1 / Real.sqrt (1 + 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    rwa [show (1 : ℝ) / Real.sqrt (1 + 0) = 1 by norm_num] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hs0 : Real.sqrt (1 + 1 / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have e0 : (n : ℝ) ^ 2 * (1 + 1 / n) = n ^ 2 + n := by
      rw [mul_add, mul_one, sq, mul_assoc, mul_one_div_cancel hn'.ne', mul_one]
    have e : Real.sqrt ((n : ℝ) ^ 2 + n) = n * Real.sqrt (1 + 1 / n) := by
      rw [← e0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
    have hterm : ∀ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + n) ≤ 1 / Real.sqrt ((n : ℝ) ^ 2 + k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.2
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn' 2
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    have hsum := Finset.card_nsmul_le_sum (Finset.Icc 1 n) _ _ hterm
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    calc 1 / Real.sqrt (1 + 1 / (n : ℝ)) = (n : ℝ) * (1 / Real.sqrt ((n : ℝ) ^ 2 + n)) := by
          rw [e]
          field_simp
      _ ≤ _ := hsum
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + k) ≤ 1 / (n : ℝ) := by
      intro k _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + k) := by
        calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn'.le).symm
          _ ≤ Real.sqrt ((n : ℝ) ^ 2 + k) := Real.sqrt_le_sqrt (by linarith)
      exact one_div_le_one_div_of_le hn' this
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 n) _ _ hterm
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hn'.ne'] at hsum
    exact hsum
