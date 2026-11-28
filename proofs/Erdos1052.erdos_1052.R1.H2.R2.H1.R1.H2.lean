import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H2

Using `two_dvd_of_isUnitaryPerfect`, `prod_eq_two_mul`, `prod_primeFactors_pow_self`, and
`card_odd_primeFactors_le`, split `n.primeFactors` into `{2}`, `R`, `S` to obtain the exact
balance equation and `S.card + R.card ≤ padicValNat 2 n + 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R1H2

open OMA.R_Erdos1052_erdos_1052_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H2 := by
  intro n hn _ h3n
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisjRS, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hprod_rhs : 2 * n =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisjRS]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1, pow_succ]
    ring
  have hbal : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    rw [← hprod_lhs, ← hprod_rhs, hsum]
  have hcnt : S.card + R.card ≤ padicValNat 2 n + 1 := by
    have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = R ∪ S := by
      rw [← hodd_part]
      ext p; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    have hle := card_odd_primeFactors_le hn
    rw [hfilt, Finset.card_union_of_disjoint hdisjRS] at hle
    omega
  exact ⟨ha1, h3mem, hbal, hcnt⟩

end ProofR1H2R2H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H2 :=
  ProofR1H2R2H1R1H2.h2
