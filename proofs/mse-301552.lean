import OMAStatements.S_mse_301552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_301552.main := by
  intro n a ha
  have key : ∀ m : ℕ, (2 : ℤ) ^ (m + 3) ∣ a ^ (2 ^ (m + 1)) - 1 := by
    intro m
    induction m with
    | zero =>
      obtain ⟨k, rfl⟩ := ha
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
      exact ⟨t, by norm_num; linear_combination 4 * ht⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * (1 + 2 ^ (m + 2) * t), ?_⟩
      have hX : a ^ (2 ^ (m + 1)) = 1 + 2 ^ (m + 3) * t := by linarith
      have e : a ^ (2 ^ (m + 1 + 1)) = (a ^ (2 ^ (m + 1))) ^ 2 := by
        rw [pow_succ 2 (m + 1), pow_mul]
      rw [e, hX]
      ring
  exact (Int.modEq_iff_dvd.mpr (key n)).symm
