import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W17P_Erdos1052_R2H2R3H2R1H2R1H2R2H2R1H1R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro c a S hodd _ha hS heq
  have h2ac_ne : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero (by positivity) hodd.pos.ne'
  have hS_ne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have h1S_ne : ∀ p ∈ S, 1 + p ≠ 0 := fun _ _ => by omega
  have hprod_ne : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hS1_ne : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1S_ne
  have hSp_ne : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hS_ne
  have hfac := congrArg (fun x => x.factorization 3) heq
  rw [Nat.factorization_mul hprod_ne hS1_ne, Nat.factorization_mul (by omega) hSp_ne,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hfac
  have hLHS : (S.filter (fun s => s % 3 = 2)).card ≤ (∏ p ∈ S, (1 + p)).factorization 3 := by
    rw [Nat.factorization_prod h1S_ne, Finsupp.finset_sum_apply]
    calc (S.filter (fun s => s % 3 = 2)).card
        = ∑ _p ∈ S.filter (fun s => s % 3 = 2), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun s => s % 3 = 2), (1 + p).factorization 3 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hm := (Finset.mem_filter.mp hp).2
            exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega : 3 ∣ 1 + p)
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hRHS1 : (2 * (2 ^ a * c)).factorization 3 = c.factorization 3 := by
    have h2 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)
    rw [Nat.factorization_mul (by norm_num) h2ac_ne,
        Nat.factorization_mul (by positivity) hodd.pos.ne',
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h2]
    ring
  have hRHS2 : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod hS_ne, Finsupp.finset_sum_apply]
    by_cases h3 : 3 ∈ S
    · have hsingle : ∑ p ∈ S, p.factorization 3 = (3 : ℕ).factorization 3 := by
        refine Finset.sum_eq_single 3 (fun p hp hp3 => ?_) (fun h => absurd h3 h)
        exact Nat.factorization_eq_zero_of_not_dvd fun h3p =>
          hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp h3p).symm)
      rw [hsingle, Nat.prime_three.factorization_self]
    · have hzero : ∑ p ∈ S, p.factorization 3 = 0 :=
        Finset.sum_eq_zero fun p hp =>
          Nat.factorization_eq_zero_of_not_dvd fun h3p =>
            h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp h3p) ▸ hp)
      omega
  omega

end W17P_Erdos1052_R2H2R3H2R1H2R1H2R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 :=
  W17P_Erdos1052_R2H2R3H2R1H2R1H2R2H2R1H1R1H1.sol
