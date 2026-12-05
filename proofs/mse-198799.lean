import OMAStatements.S_mse_198799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_198799.main := by
  intro b hb
  have hn : ¬ 3 ∣ b := by
    intro h3
    have h4 := Nat.dvd_gcd h3 (by norm_num : 3 ∣ 561)
    rw [Nat.Coprime.gcd_eq_one hb] at h4
    omega
  have h12 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h12 with h | h
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
