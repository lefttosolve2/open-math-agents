import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2 := by
  intro D x S hD hx hS heq
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos1 : ∀ p ∈ S, p + 1 ≠ 0 := fun _ _ => by omega
  have hposp : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hone : ∀ p ∈ S, 1 ≤ (p + 1).factorization 2 := by
    intro p hp
    have hodd : Odd p := (hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)
    have hdvd : 2 ∣ p + 1 := by
      rw [Nat.add_comm, ← Nat.even_iff_two_dvd]
      exact hodd.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hsum : (∏ p ∈ S, (p + 1)).factorization 2 = ∑ p ∈ S, (p + 1).factorization 2 := by
    rw [Nat.factorization_prod hpos1, Finsupp.finsetSum_apply]
  have hcard : S.card ≤ (∏ p ∈ S, (p + 1)).factorization 2 := by
    rw [hsum]
    calc
      S.card = ∑ p ∈ S, 1 := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm, Nat.one_mul]
      _ ≤ ∑ p ∈ S, (p + 1).factorization 2 := Finset.sum_le_sum hone
  have hzero : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod hposp, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero ?_
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      exact (Nat.odd_iff_not_even.mp ((hS p hp).1.odd_of_ne_two (by
        have := (hS p hp).2; omega))) (Nat.even_iff_two_dvd.mpr hd))
  have hmul := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [Nat.factorization_mul hx (Finset.prod_ne_zero_iff.mpr hpos1),
    Nat.factorization_mul hD (Finset.prod_ne_zero_iff.mpr hposp),
    Finsupp.add_apply, Finsupp.add_apply, hzero, Nat.add_zero] at hmul
  omega
