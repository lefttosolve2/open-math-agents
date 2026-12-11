import OMAStatements.S_mse_2510862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2510862.main := by
  intro a h1 hrec
  have key : ∀ n, 1 ≤ n → 0 ≤ a n ∧ a n ≤ 1 ∧ 1 - a n ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1]
      norm_num
    | succ n hn ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [hrec n hn]
      have hp : 0 < a n + 2 := by linarith
      have e : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
      refine ⟨div_nonneg (by linarith) hp.le, ?_, ?_⟩
      · rw [div_le_iff₀ hp]
        linarith
      · have b : (1 + a n) / 2 ≤ (2 * a n + 1) / (a n + 2) := by
          rw [div_le_div_iff₀ (by norm_num) hp]
          nlinarith [mul_nonneg i1 (sub_nonneg.mpr i2)]
        linarith
  have hu : Filter.Tendsto (fun n : ℕ => 1 - 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 1) := by
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_sub 1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    linarith [(key n hn).2.2]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (key n hn).2.1
