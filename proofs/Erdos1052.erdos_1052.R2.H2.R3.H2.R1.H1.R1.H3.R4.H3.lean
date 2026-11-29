import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H3 := by
  intro c a S hc ha
  dsimp only
  intro hS hbal
  have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
  have h2pow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hprodS0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hprod1S0 : ∏ p ∈ S, (1 + p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hval := congrArg (fun m : ℕ => m.factorization 3) hbal
  have h2b0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero h2pow0 hc0)
  have hprod1_v3 : (∏ p ∈ S, (1 + p)).factorization 3 = ∑ p ∈ S, (1 + p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hprod1_v3,
    Nat.factorization_mul h2b0 hprodS0, Finsupp.add_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero h2pow0 hc0), Finsupp.add_apply,
    Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (by decide : (2 : ℕ) ≠ 3),
    zero_add, zero_add,
    Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply] at hval
  have hfilt_le : (S.filter (fun p => p % 3 = 2)).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    calc (S.filter (fun p => p % 3 = 2)).card
        = ∑ _p ∈ S.filter (fun p => p % 3 = 2), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => p % 3 = 2), (1 + p).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hmod := (Finset.mem_filter.mp hp).2
          exact Nat.prime_three.factorization_pos_of_dvd (by positivity) ⟨(1 + p) / 3, by omega⟩
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hS3_le : ∑ p ∈ S, p.factorization 3 ≤ 1 := by
    have hsum_eq : ∑ p ∈ S, p.factorization 3 = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [hsum_eq, Finset.sum_ite_eq']
    split_ifs <;> omega
  have hmod3_bound : (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 := by omega
  exact ⟨hmod3_bound, fun q _ => Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2⟩
