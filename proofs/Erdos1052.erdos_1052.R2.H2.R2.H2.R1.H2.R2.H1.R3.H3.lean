import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R3.H3

A unitary perfect number `n` is even, and `2 ^ a + 1` divides its odd part `n / 2 ^ a`, where
`a = n.factorization 2`.

The product formula `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` comes from
`sum_udiv_of_isUnitaryPerfect` and `sum_udiv_eq_prod` of the merged reduction
`reductions/Erdos1052.erdos_1052.R2.lean` (ubuwaits, with lemmas from adammcarter), which is in
this step's import chain.

The evenness argument follows the merged proof
`proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H1.lean` (DPS0340): if `n` were odd, every
factor `1 + p ^ e` would be even, so `2 * n` would have at most one prime factor, forcing `n = 1`.
The divisibility follows the `h3` block of the merged proof
`proofs/Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H3.lean` (DPS0340): `2 ^ a + 1` is the factor for
`p = 2`, it is odd, so it is coprime to `2 ^ (a + 1)` and divides `n / 2 ^ a`.
-/

namespace ProofR2H2R2H2R1H2R2H1R3H3

theorem prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact ⟨hpos, (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum⟩

theorem even_of_prod {n : ℕ} (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : 2 ∣ n := by
  by_contra hodd
  have hall : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    exact even_iff_two_dvd.mp ((hpp.odd_of_ne_two hp2).pow.one_add)
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega)).trans hall
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp, Finset.prod_singleton] at hprod
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hp

theorem dvd_odd_part {n : ℕ} (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  set a := n.factorization 2 with ha_def
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.Prime.dvd_iff_one_le_factorization
      Nat.prime_two hpos.ne').mpr ha, hpos.ne'⟩
  have hd : 2 ^ a + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hsplit : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [hsplit] at hd
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  exact hcop.dvd_of_dvd_mul_left hd

end ProofR2H2R2H2R1H2R2H1R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hprod⟩ := ProofR2H2R2H2R1H2R2H1R3H3.prod_eq hn
  have ha : 1 ≤ n.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hpos.ne').mp
      (ProofR2H2R2H2R1H2R2H1R3H3.even_of_prod hpos hprod)
  exact ⟨ha, ProofR2H2R2H2R1H2R2H1R3H3.dvd_odd_part hpos hprod ha⟩
