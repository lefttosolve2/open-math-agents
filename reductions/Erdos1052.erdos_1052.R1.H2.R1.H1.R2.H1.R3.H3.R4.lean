import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R4

open scoped BigOperators

def H1 : Prop :=
  ∀ S : Finset ℕ,
    (2097 * (∏ z ∈ S, (z + 1)) ≤ 2101 * (∏ z ∈ S, (z - (S.card + 2)))) →
    (∀ z ∈ S, S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) → S.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) →
    2101 * (∏ z ∈ S, (z - (S.card + 2))) < 2097 * (∏ z ∈ S, (z + 1)) →
    S.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro hprod hsmall hlarge _ _
  obtain ⟨A, ha⟩ := hsmall
  obtain ⟨B, hb⟩ := hlarge
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hbad
  by_cases hlo : ∃ z ∈ S, z < 128
  · exact (ha n hn hsq S hS hlo).trans (le_max_left _ _)
  · push_neg at hlo
    apply le_trans _ (le_max_right A B)
    apply hb n hn hsq S hS hlo
    by_contra! h
    obtain ⟨hgap, hratio⟩ := hprod S h
    exact hbad ⟨fun z hz => ⟨hlo z hz, hgap z hz⟩, hratio⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R4
