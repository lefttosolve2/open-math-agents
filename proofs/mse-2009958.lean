import OMAStatements.S_mse_2009958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2009958.main := by
  intro k hk1 hk2 hp
  have hd : k + 1 ∣ Nat.factorial 2016 + 1 + k := by
    have h1 : k + 1 ∣ Nat.factorial 2016 := Nat.dvd_factorial (by omega) (by omega)
    have e : Nat.factorial 2016 + 1 + k = Nat.factorial 2016 + (k + 1) := by omega
    rw [e]
    exact dvd_add h1 dvd_rfl
  have hpos : 0 < Nat.factorial 2016 := Nat.factorial_pos _
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
