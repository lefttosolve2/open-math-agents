import OMAStatements.S_mo_455736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_contra hcon
  push_neg at hcon
  obtain ⟨h2, h3⟩ := hcon
  have h3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3' with h | h
  · have hd : 3 ∣ 2 * p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hplus).mp hd
    omega
  · have hd : 3 ∣ 2 * p - 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hminus).mp hd
    omega
