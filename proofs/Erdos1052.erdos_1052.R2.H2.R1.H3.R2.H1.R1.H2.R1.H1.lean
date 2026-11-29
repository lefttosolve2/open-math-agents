import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro b u S hb hS hbal r hr hr2
  have hrp : r.Prime := (hS r hr).1
  have hrb : ¬ r ∣ b := (hS r hr).2
  have hprodS_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs_ne : (2 * b) * ∏ p ∈ S, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hb) hprodS_ne
  have hlhs_ne : u * ∏ p ∈ S, (1 + p) ≠ 0 := hbal.symm ▸ hrhs_ne
  have hu_ne : u ≠ 0 := left_ne_zero_of_mul hlhs_ne
  have hprod1_ne : (∏ p ∈ S, (1 + p)) ≠ 0 := right_ne_zero_of_mul hlhs_ne
  have hf := congrArg (fun x : ℕ => x.factorization r) hbal
  have hf2 : (2 : ℕ).factorization r = 0 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2)]
  have hfb : b.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrb
  have hfpS : (∏ p ∈ S, p).factorization r = 1 := by
    rw [Nat.factorization_prod_apply fun p hp => (hS p hp).1.ne_zero]
    trans ∑ p ∈ S, (if p = r then 1 else 0)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    · simp [hr]
  rw [Nat.factorization_mul (mul_ne_zero (by decide) hb) hprodS_ne, Finsupp.add_apply,
    Nat.factorization_mul (by decide) hb, Finsupp.add_apply, hf2, hfb, hfpS,
    Nat.factorization_mul hu_ne hprod1_ne, Finsupp.add_apply,
    Nat.factorization_prod_apply fun p _ => by positivity] at hf
  have hcard_le : (S.filter (fun p => r ∣ 1 + p)).card ≤ ∑ p ∈ S, (1 + p).factorization r := by
    calc
      (S.filter (fun p => r ∣ 1 + p)).card
          = ∑ p ∈ S.filter (fun p => r ∣ 1 + p), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => r ∣ 1 + p), (1 + p).factorization r := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact (hrp.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, (1 + p).factorization r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega
