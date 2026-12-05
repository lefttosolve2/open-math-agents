import OMAStatements.S_mse_2193010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2193010.main := by
  intro n hn
  have sq8 : ∀ m : ℕ, m % 2 = 1 → ∀ k : ℕ, (m ^ 2) ^ k % 8 = 1 := by
    intro m hm k
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h2 : m % 8 % 2 = 1 := by omega
    have hm2 : m ^ 2 % 8 = 1 := by
      rw [pow_two, Nat.mul_mod]
      generalize m % 8 = t at h8 h2 ⊢
      interval_cases t <;> omega
    rw [Nat.pow_mod, hm2, one_pow]
    norm_num
  have d8 : ∀ j e : ℕ, 1 ≤ j → 3 ≤ e → 8 ∣ (2 * j) ^ e := by
    intro j e _ he
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ∣ (2 * j) ^ 3 := pow_dvd_pow_of_dvd (dvd_mul_right 2 j) 3
      _ ∣ (2 * j) ^ e := pow_dvd_pow _ he
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have a := d8 k (2 * k + 1) (by omega) (by omega)
    have b := sq8 (2 * k + 1) (by omega) k
    rw [← pow_mul] at b
    omega
  · have a := d8 (k + 1) (2 * k + 1) (by omega) (by omega)
    have b := sq8 (2 * k + 1) (by omega) (k + 1)
    rw [← pow_mul] at b
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    omega
