import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2
import Mathlib

/-!
# Erdos1087.erdos_1087.R2.H2.R2.H1: a degenerate triangle has an isosceles vertex

Three points a, b, c with pairwise distinct distances give three distinct distances, which is
choose 3 2. So two of the three distances agree, and any two of them share a vertex.
-/

open Classical in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X _ S hS hlt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  rw [hS] at hlt
  by_contra hne
  have h1 : dist a b ≠ dist a c := fun e =>
    hne ⟨a, by simp, b, by simp, c, by simp, hab, hac, hbc, e⟩
  have h2 : dist a b ≠ dist b c := fun e =>
    hne ⟨b, by simp, a, by simp, c, by simp, hab.symm, hbc, hac, by rw [dist_comm]; exact e⟩
  have h3 : dist a c ≠ dist b c := fun e =>
    hne ⟨c, by simp, a, by simp, b, by simp, hac.symm, hbc.symm, hab,
      by rw [dist_comm c a, dist_comm c b]; exact e⟩
  have hsub : ({dist a b, dist a c, dist b c} : Finset ℝ) ⊆ distanceSet {a, b, c} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
      Finset.mem_singleton]
    rcases hd with rfl | rfl | rfl
    · exact ⟨(a, b), ⟨by simp, by simp, hab⟩, rfl⟩
    · exact ⟨(a, c), ⟨by simp, by simp, hac⟩, rfl⟩
    · exact ⟨(b, c), ⟨by simp, by simp, hbc⟩, rfl⟩
  have hc3 : ({dist a b, dist a c, dist b c} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩
  have := Finset.card_le_card hsub
  unfold distinctDistances at hlt
  norm_num at hlt
  omega
