import OMAReductions.R_Erdos1052_erdos_1052_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R4 of step Erdos1052.erdos_1052.R3.H2
-- Credit: @filandra
-- Split the bound on padicValNat 2 n by the parity of padicValNat 2 n.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4

/-- Bound on the exponent of 2 when it is even. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- Bound on the exponent of 2 when it is odd. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, fun n hn => ?_⟩
  rcases Nat.even_or_odd (padicValNat 2 n) with h | h
  · exact (hA1 n hn h).trans (le_max_left _ _)
  · exact (hA2 n hn h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4
