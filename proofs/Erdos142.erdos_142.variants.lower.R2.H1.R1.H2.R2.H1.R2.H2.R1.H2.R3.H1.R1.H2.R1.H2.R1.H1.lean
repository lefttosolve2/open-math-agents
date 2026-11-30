import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @TKainZero
-- H1 := ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →     10 * N < ((A ×ˢ Finset.Icc 1 N).filter       (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →     ∃ a ∈ A, 11 ≤ ((Finset.Icc 1 N).filter       (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1
  intro N A hA hlt
  by_contra hcon
  push Not at hcon
  have hsum : ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card =
      ∑ a ∈ A, ((Finset.Icc 1 N).filter (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hle : ∑ a ∈ A, ((Finset.Icc 1 N).filter (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card
      ≤ ∑ a ∈ A, 10 := Finset.sum_le_sum fun a ha => by have := hcon a ha; omega
  have hA' : A.card ≤ N := by simpa using Finset.card_le_card hA
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega
