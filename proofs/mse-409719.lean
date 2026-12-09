import OMAStatements.S_mse_409719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_409719.main := by
  intro u h0 hrec
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs6 : Real.sqrt 2 < 6 := by nlinarith
  have P : ∀ n : ℕ, Real.sqrt 2 ≤ u n ∧ u n - Real.sqrt 2 ≤ (6 - Real.sqrt 2) * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      constructor
      · linarith
      · norm_num
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      have hv : 0 < u k := by linarith
      rw [hrec k]
      have hlow : Real.sqrt 2 ≤ u k / 2 + 1 / u k := by
        rw [div_add_div _ _ two_ne_zero hv.ne', le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (u k - Real.sqrt 2)]
      have hinv : 1 / u k ≤ Real.sqrt 2 / 2 := by
        rw [div_le_iff₀ hv]
        nlinarith [mul_le_mul_of_nonneg_left i1 hs0.le]
      have hp : (6 - Real.sqrt 2) * (1 / 2) ^ (k + 1) = (6 - Real.sqrt 2) * (1 / 2) ^ k / 2 := by
        rw [pow_succ]
        ring
      constructor
      · exact hlow
      · rw [hp]
        linarith
  have hup : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 + (6 - Real.sqrt 2) * (1 / 2) ^ n) Filter.atTop (nhds (Real.sqrt 2)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (6 - Real.sqrt 2)).const_add (Real.sqrt 2)
    rw [mul_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with n
    exact (P n).1
  · filter_upwards with n
    linarith [(P n).2]
