import OMAReductions.R_oeis_a358692_R1
import Mathlib

open OMA.S_oeis_a358692 OMA.R_oeis_a358692_R1

theorem OMA.solution : OMA.R_oeis_a358692_R1.H1 := by
  unfold H1
  simp only [g, s]
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : Nat.nth Nat.Prime 1 = 3 := by
    have hgt : 2 < Nat.nth Nat.Prime 1 := by
      rw [← hp0]
      exact Nat.nth_strictMono Nat.infinite_setOf_prime (by decide : 0 < 1)
    have hle : Nat.nth Nat.Prime 1 ≤ 3 := by
      have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime 3) = 3 :=
        Nat.nth_count Nat.prime_three
      have hc : Nat.count Nat.Prime 3 = 1 := by
        rw [Nat.count_eq_card_filter_range]
        decide
      rw [hc] at h3
      exact h3.le
    omega
  simp [hp1]
