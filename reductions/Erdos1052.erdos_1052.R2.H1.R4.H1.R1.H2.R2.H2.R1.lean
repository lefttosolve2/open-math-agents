import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2
import Mathlib

/-!
A primitive divisor at index twice the exponent is a prime of the
unitary perfect number itself. It is one modulo four and larger than
twice the exponent. Bound these incoming primes separately according
to the parity of their multiplicity in the unitary perfect number.
-/
-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

private theorem transfer {n q p a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (ha : a = n.factorization q)
    (ha2 : 2 ≤ a) (hev : Even a) (hp : p.Prime)
    (hne : (q : ZMod p) ≠ 0) (ho : orderOf (q : ZMod p) = 2 * a) :
    p ∈ n.primeFactors ∧ 4 ∣ p - 1 ∧ p ∣ 1 + q ^ a ∧ 2 * a < p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd := ZMod.orderOf_dvd_card_sub_one hne
  rw [ho] at hd
  have hle := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p - 1) hd
  have h4 : 4 ∣ p - 1 := by
    apply dvd_trans _ hd
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  have hs : ((q : ZMod p) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm a 2, ← ho, pow_orderOf_eq_one]
  have hneg : (q : ZMod p) ^ a = -1 := by
    rcases sq_eq_one_iff.mp hs with h | h
    · have hb := orderOf_dvd_of_pow_eq_one h
      rw [ho] at hb
      have := Nat.le_of_dvd (by omega : 0 < a) hb
      omega
    · exact h
  have hdiv : p ∣ 1 + q ^ a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hneg, add_neg_cancel]
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprod : p ∣ 2 * n := by
    rw [← hsum]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq)
    rwa [← ha]
  have hpn : p ∣ n := (hp.dvd_mul.mp hprod).resolve_left (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hnpos.ne'⟩, h4, hdiv, by omega⟩

/-- The primitive prime divisor input at index 2a. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → q ≠ 2 → 2 ≤ a → Even a →
    ∃ p : ℕ, p.Prime ∧ (q : ZMod p) ≠ 0 ∧ orderOf (q : ZMod p) = 2 * a

def H2 : Prop :=
  ∀ q : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    q ∈ R_even → ∀ p : ℕ,
      p ∈ n.primeFactors → 4 ∣ p - 1 → p ∣ 1 + q ^ n.factorization q →
      Even (n.factorization p) → p ≤ P

def H3 : Prop :=
  ∀ q : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    q ∈ R_even → ∀ p : ℕ,
      p ∈ n.primeFactors → 4 ∣ p - 1 → p ∣ 1 + q ^ n.factorization q →
      ¬ Even (n.factorization p) → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H2 := by
  intro hz he ho q
  obtain ⟨B, hB⟩ := he q
  obtain ⟨C, hC⟩ := ho q
  refine ⟨max B C, fun n hn hS h3 ha hsq hv hc hr hq => ?_⟩
  obtain ⟨hmem, hq2, ha2, hev⟩ := Finset.mem_filter.mp hq
  obtain ⟨p, hp, hne, hord⟩ :=
    hz q (n.factorization q) (Nat.prime_of_mem_primeFactors hmem) hq2 ha2 hev
  obtain ⟨hpn, h4, hd, hlt⟩ := transfer hn hmem rfl ha2 hev hp hne hord
  by_cases h : Even (n.factorization p)
  · have := hB n hn hS h3 ha hsq hv hc hr hq p hpn h4 hd h
    omega
  · have := hC n hn hS h3 ha hsq hv hc hr hq p hpn h4 hd h
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1
