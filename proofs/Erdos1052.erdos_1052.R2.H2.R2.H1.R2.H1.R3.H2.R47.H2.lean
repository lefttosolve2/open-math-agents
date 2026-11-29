import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2 := by
  intro D x S hD hx hS heq
  have hA : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hB : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have key : (x * ∏ p ∈ S, (p + 1)).factorization 2 = (D * ∏ p ∈ S, p).factorization 2 := by
    rw [heq]
  rw [Nat.factorization_mul hx hA, Nat.factorization_mul hD hB, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_prod (fun p _ => by omega),
    Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply] at key
  have h0 : ∑ p ∈ S, p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2
    have := (hS p hp).2
    omega
  have h1 : S.card ≤ ∑ p ∈ S, (p + 1).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    have hodd : Odd p := (hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)
    have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp hodd.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hev
  omega
