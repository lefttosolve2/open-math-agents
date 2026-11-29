import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R3
import Mathlib

namespace OMAE1052Erase2

theorem erase2_le : ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hpos hsum
  let O := n.primeFactors.erase 2
  have h2O : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      exact (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow).two_dvd
  have hOdvd : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hpow : 2 ^ O.card ∣ 2 * n := h2O.trans hOdvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ two_ne_zero)
    (mul_ne_zero two_ne_zero hpos.ne')).mpr hpow 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hle
  change O.card ≤ n.factorization 2 + 1
  omega

end OMAE1052Erase2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R3.H3 :=
  OMAE1052Erase2.erase2_le
