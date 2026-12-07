import OMAStatements.S_mse_3746528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3746528.main := by
  intro a h0 hrec
  have ge : ∀ n, 2 ≤ a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      rw [hrec]
      have : 1 ≤ Real.sqrt (a k - 1) := Real.one_le_sqrt.mpr (by linarith)
      linarith
  have step : ∀ n, a (n + 1) - 2 ≤ (a n - 2) / 2 := by
    intro n
    have hk := ge n
    rw [hrec]
    have hs1 : 1 ≤ Real.sqrt (a n - 1) := Real.one_le_sqrt.mpr (by linarith)
    have hss : Real.sqrt (a n - 1) ^ 2 = a n - 1 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (a n - 1) - 1)]
  have bound : ∀ n, a n - 2 ≤ (a 0 - 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := step k
      rw [pow_succ, ← div_div]
      linarith
  have lim : Filter.Tendsto (fun n : ℕ => (a 0 - 2) / 2 ^ n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hz : Filter.Tendsto (fun n => a n - 2) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (ge n)) bound lim
  have h2 := hz.add_const 2
  simpa using h2
