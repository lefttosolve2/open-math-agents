import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3.H3 := by

  intro n hpos h2dvd hbal
  have hn0 : n ≠ 0 := hpos.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hge1 : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have hsplit_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hsplit_n : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem, hself]
  constructor
  · have hdvd_2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [← hbal, hsplit_lhs, add_comm]
      exact dvd_mul_right _ _
    have hndiv : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
      rw [pow_succ', mul_assoc, hndiv]
    rw [h2n_eq] at hdvd_2n
    have hodd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
      obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
      omega
    have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right _
    exact hcop.dvd_of_dvd_mul_left hdvd_2n
  · have hP1_pos : 0 < ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_pos fun _ _ => by positivity
    have hlt1 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) <
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hP1_pos
    rw [← hsplit_lhs, hbal, ← hsplit_n] at hlt1
    have hlt2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) <
        2 ^ n.factorization 2 * (2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hlt2

