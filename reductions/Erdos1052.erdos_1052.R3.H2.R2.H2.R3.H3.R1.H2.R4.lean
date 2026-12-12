import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R1.H2.R4 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R4

-- A primitive prime divisor of 2 ^ (2 * a) - 1 has order 2 * a.
-- For a > 3 the base-two exception to Zsigmondy does not apply.
def H1 : Prop :=
  ∀ a : ℕ, 3 < a → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ a < q

-- Transfer odd prime divisors of the unitary divisor sum back to n.
def H2 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 3 < n.factorization 2 →
    q.Prime → q ∣ 2 ^ (n.factorization 2) + 1 → q ∣ n

-- The remaining bound concerns only primes shared by the two factors.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    q ∣ n → q ∣ 2 ^ (n.factorization 2) + 1 → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  intro hlarge hdiv hbound
  obtain ⟨B, hB⟩ := hbound
  refine ⟨max 3 B, fun n hn => ?_⟩
  by_cases ha : 3 < n.factorization 2
  · obtain ⟨q, hq, hplus, hlt⟩ := hlarge _ ha
    exact (hlt.le.trans (hB n q hn hq (hdiv n q hn ha hq hplus) hplus)).trans
      (le_max_right _ _)
  · exact (Nat.le_of_not_gt ha).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R4
