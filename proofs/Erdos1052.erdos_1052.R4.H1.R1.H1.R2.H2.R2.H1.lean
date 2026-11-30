import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R4.H1.R1.H1.R2.H2.R2.H1: hypothesis H1 of the reduction
Erdos1052.erdos_1052.R4.H1.R1.H1.R2.H2.R2.

Two distinct prime factors of m cannot both have their square above m. Their product divides m,
so it is at most m, while the smaller of the two primes puts that product above the square of the smaller prime, which exceeds m by hypothesis. Credit: @DataCraftsmanAU.
-/

/-- At most one prime factor of m has its square above m. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2.H1 := by
  intro m
  by_contra hcon
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (Nat.lt_of_not_le hcon)
  obtain ⟨hpp, hmp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq'', hmq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hppr, hdvp, hmnz⟩ := Nat.mem_primeFactors.mp hpp
  obtain ⟨hqpr, hdvq, _⟩ := Nat.mem_primeFactors.mp hq''
  have hdvd : p * q ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hppr hqpr).mpr hpq) hdvp hdvq
  have hle : p * q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hmnz) hdvd
  have hgt : m < p * q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt'
    · calc m < p ^ 2 := hmp
        _ = p * p := by ring
        _ < p * q := mul_lt_mul_of_pos_left hlt (Nat.Prime.pos hppr)
    · calc m < q ^ 2 := hmq
        _ = q * q := by ring
        _ < q * p := mul_lt_mul_of_pos_left hgt' (Nat.Prime.pos hqpr)
        _ = p * q := Nat.mul_comm q p
  exact Nat.lt_irrefl m (Nat.lt_of_lt_of_le hgt hle)
