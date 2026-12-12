import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R3

open Polynomial

/-- An index prime dividing a cyclotomic value dominates every index prime.
The part of the index coprime to that prime is a multiplicative order
and hence divides the predecessor of the prime. -/
def H1 : Prop :=
  ∀ x k r : ℕ, r ∈ k.primeFactors →
    r ∈ (eval (x : ℤ) (cyclotomic k ℤ)).natAbs.primeFactors →
    ∀ q ∈ k.primeFactors, q ≤ r

/-- Count rough-exponent sources by the support of their cyclotomic values,
allowing the largest index prime as a source-dependent exception. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧
      (∃ q ∈ (n.factorization p).primeFactors, M + 2 < q) ∧
      (∀ r ∈ (eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs.primeFactors,
        r ∈ E ∨ (r ∈ (2 * n.factorization p).primeFactors ∧
          ∀ q ∈ (2 * n.factorization p).primeFactors, q ≤ r))) → P.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H3 := by
  intro largest count J
  obtain ⟨M, C, bound⟩ := count J
  refine ⟨M, C, ?_⟩
  intro n hn four E P size sources
  apply bound n hn four E P size
  intro p hp
  obtain ⟨pn, odd, repeated, rough, recipients⟩ := sources p hp
  have pos := (Nat.prime_of_mem_primeFactors pn).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors pn)
  have support := OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.indexedSupport
    hn pn (by omega) E recipients
  refine ⟨pn, odd, rough, ?_⟩
  intro r hr
  rcases Finset.mem_union.mp (support hr) with he | hi
  · exact Or.inl he
  · exact Or.inr ⟨hi, largest p _ r hi hr⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R3
