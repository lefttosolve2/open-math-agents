import OMAStatements.S_mse_3223912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3223912.main := by
  intro n
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · right
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have e : 3 ^ (3 * k) = 27 ^ k := by
      rw [pow_mul]
      norm_num
    have h27 : 27 ^ k % 13 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [e]
    omega
  · left
    have hsq : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
    have h3 : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    omega
  · left
    have hsq : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
    have h3 : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    omega
