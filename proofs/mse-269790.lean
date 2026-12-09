import OMAStatements.S_mse_269790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_269790.main := by
  intro p hp h
  have h3 : p = 3 := by
    by_contra hne
    have hnd : ¬ 3 ∣ p := by
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by
      rcases hp3 with h1 | h1 <;> rw [Nat.pow_mod, h1] <;> norm_num
    have hd : 3 ∣ p ^ 2 + 8 := by omega
    have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
    omega
  subst h3
  norm_num
