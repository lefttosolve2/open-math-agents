import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R3.H3

Credit: @DPS0340
-/

namespace ProofR2H2R2H2R1H1R1H2R3H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hprod_self : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.factorization_prod_pow_eq_self hpos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra h0
    have hf2 : n.factorization 2 = 0 := by omega
    have h2nd : ¬ 2 ∣ n := fun hd => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd; omega
    have h2npf : 2 ∉ n.primeFactors := fun h => h2nd (Nat.dvd_of_mem_primeFactors h)
    have hne1 : n ≠ 1 := by rintro rfl; simp at hsum
    have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hvl : n.primeFactors.card ≤ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => by
              have hp2 : p ≠ 2 := fun h2 => h2npf (h2 ▸ hp)
              obtain ⟨t, ht⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow (n := n.factorization p)
              exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨t + 1, by omega⟩
    have hvr : (2 * n).factorization 2 = 1 := by
      rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, hf2, add_zero]
    rw [hsum, hvr] at hvl
    have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hneq : n = q ^ n.factorization q := by
      have := hprod_self.symm; rw [hq_eq, Finset.prod_singleton] at this; exact this
    rw [hq_eq, Finset.prod_singleton, ← hneq] at hsum
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [h2mul] at hdvd2n
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  exact ⟨ha1, hcop.dvd_of_dvd_mul_left hdvd2n⟩

end ProofR2H2R2H2R1H1R1H2R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R3.H3 :=
  ProofR2H2R2H2R1H1R1H2R3H3.h3
