import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2
-- Credit: @athenasgarden

/-!
# Split by the counted prime itself, not by its source shift

The target counts the set V of primes p with p ^ 2 dividing some shift
1 + q ^ n.factorization q, over all q in n.primeFactors. Earlier splits of
this step cut V by the source q (the 2-shift, the simple odd shifts, the
repeated-core shifts) or added evenness premises about n. This split cuts
by the counted prime p instead, in two genuinely different pieces:

- `H1` is the structural containment: every counted prime other than 2
  already lies in S. The reason lives in the unitary balance equation:
  each shift divides the product of all shifts, which equals 2 * n, so
  p ^ 2 dividing a shift and p odd force p ^ 2 dividing n, which is
  exactly membership in S. This is a divisibility-ledger argument about
  individual primes, with no counting in it.
- `H2` is the uniform bound on S itself under the same hypotheses,
  including the failure of the admissibility alternative (either some
  member of S is below 128 or too close to the cardinality, or the
  product of (z + 1) / (z - 2 - S.card) over S exceeds 2101 / 2097).
  This is the analytic counting core: bounding how many odd primes can
  be squared divisors of such an n at all.

Once both are known, V sits inside S together with the single extra
prime 2, so the cardinality of V is at most S.card + 1, and `main` is
just that inclusion plus the two cardinality estimates.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

/-- Every counted prime other than 2 already lies in S. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (n.primeFactors.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors.filter
      (fun p => p ^ 2 ∣ 1 + q ^ n.factorization q))) ⊆ S ∪ {2}

/-- The set S of odd squared prime divisors is uniformly bounded. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K + 1, ?_⟩
  intro n hn hnsq S hS hfail
  have hsub := h1 n hn hnsq S hS hfail
  have hbound := hK n hn hnsq S hS hfail
  have hcard1 : (n.primeFactors.biUnion (fun q =>
      (1 + q ^ n.factorization q).primeFactors.filter
        (fun p => p ^ 2 ∣ 1 + q ^ n.factorization q))).card ≤ (S ∪ {2}).card :=
    Finset.card_le_card hsub
  have hcard2 : (S ∪ {2}).card ≤ S.card + 1 := by
    have h := Finset.card_union_le S ({2} : Finset ℕ)
    simp only [Finset.card_singleton] at h
    exact h
  show (n.primeFactors.biUnion (fun q =>
      (1 + q ^ n.factorization q).primeFactors.filter
        (fun p => p ^ 2 ∣ 1 + q ^ n.factorization q))).card ≤ K + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
