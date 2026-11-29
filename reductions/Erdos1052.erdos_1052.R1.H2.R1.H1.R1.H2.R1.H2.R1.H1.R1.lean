import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @zangetsu787
--
-- The step asks for a uniform bound on the 2-adic valuation a = padicValNat 2 n in the
-- branch where 5 is the only repeated odd prime and v_5(n) = 4.  Split it into a
-- structural finiteness statement (only boundedly many distinct primes can occur) and
-- an arithmetic statement bounding a by a function of that number of primes.  The
-- structural lemma is where the unitary-perfect abundancy budget is used; the
-- arithmetic lemma is the valuation/component computation.  Together they close the
-- step by composing the two bounds.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∀ K n : ℕ, n.primeFactors.card ≤ K →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ 2 ^ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hfin hval
  obtain ⟨K, hK⟩ := hfin
  refine ⟨2 ^ K, ?_⟩
  intro n hn hS h5 hmod hge hq h15 h25 h27
  exact hval K n (hK n hn hS h5) hn hS h5 hmod hge hq h15 h25 h27

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
