import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib

theorem cov2test (S U0 U1 E : Finset ℕ) (f0 f1 : ℕ → ℕ)
    (h : ∀ x ∈ S, (∃ j ∈ U0, f0 j = x) ∨ (∃ j ∈ U1, f1 j = x) ∨ x ∈ E) :
    S.card ≤ (U0.filter (fun j => f0 j ∈ S)).card + (U1.filter (fun j => f1 j ∈ S)).card + E.card := by
  classical
  let F0 := U0.filter (fun j => f0 j ∈ S)
  let F1 := U1.filter (fun j => f1 j ∈ S)
  change S.card ≤ F0.card + F1.card + E.card
  have hsub : S ⊆ (F0.image f0 ∪ F1.image f1) ∪ E := by
    intro x hx
    rcases h x hx with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | hE
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩, e⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩, e⟩
    · exact Finset.mem_union_right _ hE
  have b1 := Finset.card_le_card hsub
  have b2 := Finset.card_union_le (F0.image f0 ∪ F1.image f1) E
  have b3 := Finset.card_union_le (F0.image f0) (F1.image f1)
  have a0 : (F0.image f0).card ≤ F0.card := Finset.card_image_le
  have a1 : (F1.image f1).card ≤ F1.card := Finset.card_image_le
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H3 := by
  intro N S hN hS
  have hcov := cov2test S (Finset.Icc 1 (N / 2)) (Finset.Icc 1 ((N - 1) / 2)) {1}
    (fun j => 0 + j * 2) (fun j => 1 + j * 2) ?_
  · simpa using hcov
  · intro x hx
    have hxI := Finset.mem_Icc.mp (hS hx)
    by_cases hx1 : x = 1
    · exact Or.inr (Or.inr (by simp [hx1]))
    by_cases he : x % 2 = 0
    · left
      refine ⟨x / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · right; left
      have ho : x % 2 = 1 := by omega
      refine ⟨(x - 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
