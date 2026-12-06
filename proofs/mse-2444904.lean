import OMAStatements.S_mse_2444904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2444904.main := by
  intro F _ _ a hodd hord
  have hq2 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := hodd
  have e : (Fintype.card F - 1) / 2 = k := by omega
  rw [e]
  have hsq : a ^ k * a ^ k = 1 := by
    rw [← pow_add, show k + k = Fintype.card F - 1 by omega, ← hord, pow_orderOf_eq_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exfalso
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · exact h
