import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1

open Finset

/-- Uniform concentration bound for simple prime factors in an odd prime residue class. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ r : ℕ, r.Prime → r ≠ 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1)).card ≤ B

/-- An odd prime divides all but at most one shift in a fixed-valuation chain. -/
def H2 : Prop :=
  ∀ (T : Finset ℕ) (e : ℕ), (∀ p ∈ T, (p + 1).factorization 2 = e) →
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) →
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ T.card ≤ (T.filter (fun p => r ∣ p + 1)).card + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨B, hB⟩ hchain
  refine ⟨B + 1, ?_⟩
  intro n S hn _ _ _ T hT _ _ hc e he
  obtain ⟨r, hr, hodd, hcard⟩ := hchain T e he hc
  apply hcard.trans
  apply Nat.add_le_add_right
  apply le_trans _ (hB n hn r hr hodd)
  apply card_le_card
  intro p hp
  obtain ⟨hpT, hd⟩ := mem_filter.mp hp
  obtain ⟨hpN, hne, hsimple⟩ := mem_filter.mp (hT hpT)
  exact mem_filter.mpr ⟨hpN, hne, hsimple, hd⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1
