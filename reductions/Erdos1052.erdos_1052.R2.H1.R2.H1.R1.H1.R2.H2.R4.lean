import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H2.R4 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R4

-- A unit modulo an odd prime square has order dividing p times (p - 1).
-- When p divides the order it must divide e, since p is odd.
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod (p ^ 2)) ≠ 0 →
    orderOf (q : ZMod (p ^ 2)) ∣ 2 * e →
    p ∣ e ∨ (q : ZMod (p ^ 2)) ^ (p - 1) = 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      p ∣ n.factorization q → p ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      (q : ZMod (p ^ 2)) ^ (p - 1) = 1 → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H2 := by
  intro hlift ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn hcard p hp hodd q hq hpos hdouble hsingle
  rcases hlift p q (n.factorization q) hp hodd hpos hdouble with hdvd | hpow
  · exact (hB n hn hcard p hp hodd q hq hpos hdouble hsingle hdvd).trans (le_max_left B C)
  · exact (hC n hn hcard p hp hodd q hq hpos hdouble hsingle hpow).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R4
