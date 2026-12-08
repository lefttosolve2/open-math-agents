import OMAStatements.S_mse_1396012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1396012.main := by
  intro n hp h
  have hn4 : n % 4 = 2 := by
    have h16 : 16 ^ (n / 4) % 5 = 1 := by
      have := (show 16 ≡ 1 [MOD 5] by decide).pow (n / 4)
      rw [one_pow] at this
      exact this
    have hsplit : 2 ^ n = 16 ^ (n / 4) * 2 ^ (n % 4) := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul]
      norm_num
    have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h5 : 2 ^ n % 5 = 4 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    rw [hsplit, Nat.mul_mod, h16, one_mul, Nat.mod_mod] at h5
    generalize n % 4 = r at h5 hr ⊢
    interval_cases r <;> first | rfl | (norm_num at h5)
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hfac : 2 ^ n - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    rw [hm, mul_comm, pow_mul]
    generalize 2 ^ m = X at h1 ⊢
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    have e : (Y + 1) ^ 2 = Y * (Y + 2) + 1 := by ring
    rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hfac] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
  · omega
  · rw [hfac, h2]
    omega
