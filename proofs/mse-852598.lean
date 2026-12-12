import OMAStatements.S_mse_852598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_852598.main := by
  intro k hk1 hk50 hp
  have hd : k + 1 ∣ Nat.factorial 51 := Nat.dvd_factorial (by omega) (by omega)
  have hd2 : k + 1 ∣ Nat.factorial 51 + 1 + k := by
    have := Nat.dvd_add hd (dvd_refl (k + 1))
    rwa [show Nat.factorial 51 + (k + 1) = Nat.factorial 51 + 1 + k by ring] at this
  have hpos := Nat.factorial_pos 51
  rcases hp.eq_one_or_self_of_dvd _ hd2 with h | h
  · omega
  · omega
