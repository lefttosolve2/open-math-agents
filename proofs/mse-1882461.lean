import OMAStatements.S_mse_1882461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1882461.main := by
  intro n hn
  have hc : ((2 : ℝ) ^ n - 1) = ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    norm_num
  rw [hc, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h4 : (2 ^ (k + 2) - 1) % 4 = 3 := by
    rw [pow_succ, pow_succ]
    omega
  rw [hr] at h4
  have hm : r * r % 4 = (r % 4) * (r % 4) % 4 := Nat.mul_mod _ _ _
  have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr4 with h | h | h | h <;> rw [h] at hm <;> omega
