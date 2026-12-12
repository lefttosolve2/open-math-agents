import OMAStatements.S_mse_485359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_485359.main := by
  have key : ∀ p : ℕ, p.Prime → p ≠ 3 → p ^ 2 % 3 = 1 := by
    intro p hp h3
    have hn : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  intro p q r hp hq hr hp3 hq3 hr3
  have a := key p hp hp3
  have b := key q hq hq3
  have c := key r hr hr3
  omega
