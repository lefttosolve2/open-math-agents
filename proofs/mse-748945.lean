import OMAStatements.S_mse_748945
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_748945.main := by
  intro n hn
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have e : (2 : ℝ) ^ n - 1 = ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow]
    norm_num
  rw [e, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have h4 : 4 ∣ 2 ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact ⟨2 ^ k, by ring⟩
  have hr2 : r * r % 4 = 0 ∨ r * r % 4 = 1 := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      subst ht
      have : (t + t) * (t + t) = 4 * (t * t) := by ring
      rw [this]
      omega
    · right
      subst ht
      have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
      rw [this]
      omega
  omega
