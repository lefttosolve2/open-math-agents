import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace W28P_Erdos1052_R2H2R3H2R1H1R3H2R3H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R3.H1 := by
  intro c a S hodd ha hS heq
  have h2a_ne : 2 ^ a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := hodd.pos.ne'
  have h2ac_ne : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero h2a_ne hc_ne
  have hnot2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hS_odd : ∀ p ∈ S, Odd p := fun p hp => by
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact (hS p hp).1.odd_of_ne_two hne2
  have hS_ne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have h1S_ne : ∀ p ∈ S, 1 + p ≠ 0 := fun _ _ => by omega
  have hprod_ne : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hS1_ne : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1S_ne
  have hSp_ne : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hS_ne
  have hfac := congrArg (fun x => x.factorization 2) heq
  rw [Nat.factorization_mul hprod_ne hS1_ne, Nat.factorization_mul (by omega) hSp_ne,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hfac
  have hRHS1 : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by norm_num) h2ac_ne, Nat.factorization_mul h2a_ne hc_ne,
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnot2c]
    ring
  have hRHS2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod hS_ne, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd
        (fun h => (Nat.not_even_iff_odd.mpr (hS_odd p hp)) (even_iff_two_dvd.mpr h))
  have hLHS : (S.filter (fun p => p % 4 = 3)).card + S.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_prod h1S_ne, Finsupp.finsetSum_apply]
    let Q := S.filter (fun p => p % 4 = 3)
    have hsplit : ∑ p ∈ S, (1 + p).factorization 2 =
        (∑ p ∈ Q, (1 + p).factorization 2) + (∑ p ∈ S \ Q, (1 + p).factorization 2) := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have hQ : 2 * Q.card ≤ ∑ p ∈ Q, (1 + p).factorization 2 := by
      calc 2 * Q.card = ∑ _p ∈ Q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ Q, (1 + p).factorization 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have h4 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
            exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega : 2 ^ 2 ∣ 1 + p)
    have hR : (S \ Q).card ≤ ∑ p ∈ S \ Q, (1 + p).factorization 2 := by
      calc (S \ Q).card = ∑ _p ∈ S \ Q, 1 := by simp
        _ ≤ ∑ p ∈ S \ Q, (1 + p).factorization 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hodd_p := hS_odd p (Finset.mem_sdiff.mp hp).1
            exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (odd_one.add_odd hodd_p).two_dvd
    have hcard : (S \ Q).card + Q.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    dsimp only [Q] at hsplit hQ hR hcard
    omega
  omega

end W28P_Erdos1052_R2H2R3H2R1H1R3H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R3.H1 :=
  W28P_Erdos1052_R2H2R3H2R1H1R3H2R3H1.sol
