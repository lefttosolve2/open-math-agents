import OMAStatements.S_mse_935417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_935417.main := by
  intro p hp h5
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h5' : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h
    omega
  have hp4 : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ hp.pos
  have h10 : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  refine (Nat.modEq_iff_dvd' hp4).mp ?_
  unfold Nat.ModEq
  rcases h10 with h | h | h | h <;> simp [Nat.pow_mod, h]
