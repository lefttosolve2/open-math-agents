import OMAStatements.S_mse_4677188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4677188.main := by
  intro x h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ k hk ih =>
    rw [hrec k hk]
    obtain ⟨a, b⟩ := ih
    have ht : 0 < x k := by linarith
    have hu : 2 / x k * x k = 2 := div_mul_cancel₀ 2 ht.ne'
    have hu0 : 0 < 2 / x k := by positivity
    constructor
    · nlinarith [mul_nonneg hu0.le (sub_nonneg.2 b), hu]
    · nlinarith [mul_nonneg (sub_nonneg.2 a) (show 0 ≤ 2 - x k by linarith), ht, hu]
