import OMAStatements.S_mse_3958964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3958964.main := by
  intro n
  have key : ∃ c : ℤ, (5 : ℤ) ^ n = 8 * (n : ℤ) ^ 2 - 4 * n + 1 + 64 * c := by
    induction n with
    | zero => exact ⟨0, by norm_num⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨m, hm⟩ := Int.even_mul_succ_self ((n : ℤ) - 1)
      refine ⟨m + 5 * c, ?_⟩
      push_cast
      linear_combination 5 * hc + 32 * hm
  obtain ⟨c, hc⟩ := key
  rw [hc]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-c, by ring⟩
