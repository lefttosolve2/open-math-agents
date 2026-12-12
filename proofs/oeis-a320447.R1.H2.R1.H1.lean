import OMAReductions.R_oeis_a320447_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

open OMA.S_oeis_a320447

private theorem complement_eq_two {n p : ℕ} (hn : 210 < n) (ho : Odd n)
    (hm : n ∈ a320447Set) (hp : p.Prime) (hl : n ≤ 2*p) (hu : p < n) : n - p = 2 := by
  have hno := Nat.odd_iff.mp ho
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hc := hm.2 p hp hl hu
  by_contra h
  have hco := Nat.odd_iff.mp (hc.odd_of_ne_two h)
  omega

private theorem prime_not_dvd_three {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p % 3 ≠ 0 := by
  intro h
  have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem OMA.solution : OMA.R_oeis_a320447_R1_H2_R1.H1 := by
  intro n hn ho hm
  have hno := Nat.odd_iff.mp ho
  have hk : (n / 2).Prime := by
    obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2 - 1) (by omega)
    have he : p = n / 2 := by
      by_contra hne
      have h := complement_eq_two hn ho hm hp (by omega) (by omega)
      omega
    exact he ▸ hp
  have hp2 : (n - 2).Prime := by
    obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have he : p = n - 2 := by
      have h := complement_eq_two hn ho hm hp (by omega) (by omega)
      omega
    exact he ▸ hp
  refine ⟨hk, hp2, ?_⟩
  have hk2 := Nat.odd_iff.mp (hk.odd_of_ne_two (by omega))
  have hk3 := prime_not_dvd_three hk (by omega)
  have hp3 := prime_not_dvd_three hp2 (by omega)
  have hr3 : (n / 2) % 3 = 1 := by
    by_contra h
    have hr2 : (n / 2) % 3 = 2 := by omega
    have hmul : n - 2 = 3 * (2 * ((n / 2) / 3) + 1) := by omega
    exact hp3 (Nat.mod_eq_zero_of_dvd ⟨_, hmul⟩)
  have h₂ : ((n / 2) % 6) % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] using hk2
  have h₃ : ((n / 2) % 6) % 3 = 1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)] using hr3
  have hr6 : (n / 2) % 6 = 1 := by omega
  have he : n = 12 * ((n / 2) / 6) + 3 := by omega
  rw [he, Nat.mul_add_mod]
