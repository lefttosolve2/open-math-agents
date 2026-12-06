import OMAStatements.S_mse_2559687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2559687.main := by
  intro a h1 h2 hrec
  have key : ∀ n, 1 ≤ n → a n = 5 / 3 + 4 / 3 * (-1 / 2 : ℝ) ^ n ∧ a (n + 1) = 5 / 3 + 4 / 3 * (-1 / 2 : ℝ) ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨by rw [h1]; norm_num, ?_⟩
      norm_num [h2]
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hrec n hn
      rw [show n + 2 = n + 1 + 1 by ring] at hr
      rw [hr, ih.1, ih.2]
      ring
  have hl : Filter.Tendsto (fun n : ℕ => 5 / 3 + 4 / 3 * (-1 / 2 : ℝ) ^ n) Filter.atTop (nhds (5 / 3)) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (-1 / 2 : ℝ)) (by rw [abs_lt]; constructor <;> norm_num)
    simpa using (h0.const_mul (4 / 3)).const_add (5 / 3)
  refine hl.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (key n hn).1.symm
