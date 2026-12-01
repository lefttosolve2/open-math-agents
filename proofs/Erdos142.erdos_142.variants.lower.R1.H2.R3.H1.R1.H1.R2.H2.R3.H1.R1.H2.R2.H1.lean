import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2
import Mathlib

/-!
# Half of the sumset lies below N or half lies in [N, 2N - 2]

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R1.H2.R2 of Erdős 142 (reduction by @drdedge):
for A ⊆ range N, the sumset A + A has at least half of its elements below N or at least half in
[N, 2N - 2]. Elementary.

Proof. every sum of two elements of A is at most 2N - 2, so the sumset is the union of its part
below N and its part in [N, 2N - 2]; one of the two parts has at least half of the elements.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2.H1 := by
  intro N A hA
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2) := ⟨_, rfl⟩
  rw [← hS]
  have hsub : S ⊆ (S ∩ Finset.range N) ∪ (S ∩ Finset.Icc N (2 * N - 2)) := by
    intro x hx
    have hx' := hx
    rw [hS] at hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
    have hp' := Finset.mem_product.mp hp
    have h1 := Finset.mem_range.mp (hA hp'.1)
    have h2 := Finset.mem_range.mp (hA hp'.2)
    by_cases h : p.1 + p.2 < N
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_range.mpr h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_contra hcon
  push Not at hcon
  omega
