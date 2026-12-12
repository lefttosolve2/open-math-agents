import OMAStatements.S_mse_494404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_494404.main := by
  intro m
  induction m with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨t, ht⟩ : (6 : ℤ) ∣ 7 ^ n - 1 := by
      have h6 := sub_dvd_pow_sub_pow (7 : ℤ) 1 n
      norm_num at h6
      exact h6
    refine ⟨3 * a + 2 * t - 1, ?_⟩
    rw [pow_succ (3 : ℤ) (n + 1), pow_succ (7 : ℤ) n]
    linear_combination 3 * ha + 4 * ht
