import OMAStatements.S_mse_835936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_835936.main := by
  intro a h1 hrec
  have key : ∀ n, 1 ≤ n → 0 < a n ∧ a n < 1 ∧ (n : ℝ) * a n ≤ 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1]
      norm_num
    | succ k hk ih =>
      obtain ⟨ha0, ha1, hka⟩ := ih
      rw [hrec k hk]
      push_cast
      refine ⟨by nlinarith [mul_pos ha0 (sub_pos.mpr ha1)], by nlinarith [sq_nonneg (a k)], ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - k * a k) (by linarith : (0 : ℝ) ≤ 1 - a k),
        sq_nonneg (a k)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (key n hn).1.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨_, _, h3⟩ := key n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn']
    linarith
