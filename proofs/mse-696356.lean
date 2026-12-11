import OMAStatements.S_mse_696356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_696356.main := by
  intro F _ _ n hn
  obtain ⟨k, hp, hk⟩ := FiniteField.card F (ringChar F)
  have hd : ringChar F ∣ 2 ^ n := by
    rw [← hn, hk]
    exact dvd_pow_self _ k.pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
