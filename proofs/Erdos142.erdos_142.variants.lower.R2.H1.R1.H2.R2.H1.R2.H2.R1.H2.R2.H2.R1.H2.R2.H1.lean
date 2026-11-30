import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro N A hlt
  have hcov : A ⊆
      A.filter (fun x => A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N) ∪
      A.filter (fun x => N < A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases h : A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, not_le.mp h⟩)
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega
