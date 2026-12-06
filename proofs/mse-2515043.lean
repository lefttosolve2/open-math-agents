import OMAStatements.S_mse_2515043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2515043.main := by
  intro a h1 hrec
  have key : ∀ n, 1 ≤ n → 1 / 3 ≤ a n ∧ a n - 1 / 3 ≤ 8 / 9 * (3 / 4 : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1]
      norm_num
    | succ n hn ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [hrec n hn]
      have hp : 0 < 3 * a n + 3 := by linarith
      have b1 : 1 / 3 ≤ 4 * a n / (3 * a n + 3) := by
        rw [le_div_iff₀ hp]
        linarith
      have b2 : 4 * a n / (3 * a n + 3) ≤ 1 / 3 + 3 / 4 * (a n - 1 / 3) := by
        rw [div_le_iff₀ hp]
        nlinarith [sq_nonneg (a n - 1 / 3)]
      have e : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4) ^ n * (3 / 4) := pow_succ _ _
      constructor
      · exact b1
      · linarith
  have hu : Filter.Tendsto (fun n : ℕ => 1 / 3 + 8 / 9 * (3 / 4 : ℝ) ^ n) Filter.atTop (nhds (1 / 3)) := by
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul (8 / 9)).const_add (1 / 3)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (key n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    linarith [(key n hn).2]
