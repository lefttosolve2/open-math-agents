import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2
import Mathlib

namespace ProofH1
private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hsum]

theorem prove : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H1 := by

  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  refine ⟨?_, hbal⟩
  by_contra hndvd
  have hf2 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have h2not : 2 ∉ n.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hne_pf : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow (n := n.factorization p)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hne_pf; omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = q ^ n.factorization q := by
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at h
    rw [hq, Finset.prod_singleton] at hself
    exact hself.symm
  rw [hq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

end ProofH1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H1 := ProofH1.prove
