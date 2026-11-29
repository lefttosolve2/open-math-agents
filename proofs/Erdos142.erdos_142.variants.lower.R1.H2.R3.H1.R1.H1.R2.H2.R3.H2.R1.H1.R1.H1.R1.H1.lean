import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Half of the sumset lies below n or half lies in [n, 2n - 2]

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1.H1.R1.H1.R1 of Erdős 142 (reduction by
@drdedge): for B ⊆ range n, the sumset B + B has at least half of its elements below n or at least
half in [n, 2n - 2]. Elementary.

Proof. every sum of two elements of B is at most 2n - 2, so the sumset is the union of its part
below n and its part in [n, 2n - 2]; one of the two parts has at least half of the elements.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro n B hB
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = (B ×ˢ B).image (fun q : ℕ × ℕ => q.1 + q.2) := ⟨_, rfl⟩
  rw [← hS]
  have hsub : S ⊆ (S ∩ Finset.range n) ∪ (S ∩ Finset.Icc n (2 * n - 2)) := by
    intro x hx
    have hx' := hx
    rw [hS] at hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
    have hp' := Finset.mem_product.mp hp
    have h1 := Finset.mem_range.mp (hB hp'.1)
    have h2 := Finset.mem_range.mp (hB hp'.2)
    by_cases h : p.1 + p.2 < n
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_range.mpr h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_contra hcon
  push Not at hcon
  omega
