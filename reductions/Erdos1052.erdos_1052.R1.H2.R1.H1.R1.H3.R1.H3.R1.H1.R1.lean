import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1
-- Credit: @threepeakschallenge
-- Rationale: the step's coverage clause says every repeated prime z in S is supplied either by the seed
-- (z^2 | 2^a + 1) or by an external donor p (z | 1 + p^(e_p)).  The existing splits (PR #40037 donor-type
-- split for the least repeated prime, PR #44123 2-adic split of a) never branch on this disjunction
-- GLOBALLY over the support.  H1 is the seed-covered world (every z in S satisfies z^2 | 2^a + 1, so all
-- repeated primes carry order conditions ord_z(2) | 2a, ord_z(2) ∤ a against the single number 2^a + 1,
-- and divisor-lattice analysis of that one number is the tool); H2 is the donor world (some z genuinely
-- needs an external p with z | 1 + p^(e_p), so the donor digraph on repeated primes is live and descent
-- along it is the tool).  The two branches demand genuinely different arguments and neither restates
-- the target.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-- H1: the seed-covered world.  Every repeated prime z in S satisfies z^2 | 2^a + 1. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

/-- H2: the donor world.  Some repeated prime z in S does NOT satisfy z^2 | 2^a + 1, so the coverage
clause forces an external donor p | n with z | 1 + p^(e_p). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∃ z ∈ S, ¬ z ^ 2 ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨A1, f1⟩ := h1
  obtain ⟨A2, f2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n huni S hmem hcard hprod hf3 heven hq hcover
  rcases Classical.em (∃ z ∈ S, ¬ z ^ 2 ∣ 2 ^ padicValNat 2 n + 1) with hdon | hnone
  · exact (f2 n huni S hmem hcard hprod hf3 heven hq hdon hcover).trans (Nat.le_max_right _ _)
  · refine (f1 n huni S hmem hcard hprod hf3 heven hq ?_).trans (Nat.le_max_left _ _)
    intro z hz
    by_contra hns
    exact hnone ⟨z, hz, hns⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
