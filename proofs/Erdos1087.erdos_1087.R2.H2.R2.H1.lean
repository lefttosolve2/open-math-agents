import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2
import Mathlib

/-!
# Degenerate three-point subsets in a metric space

If a 3-element subset `S` of a metric space determines fewer than `3.choose 2 = 3` distinct
distances, then two of the three pairwise distances coincide, so the shared vertex is equidistant
from the other two vertices.
-/

open Finset Erdos1087
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X _ S hcard hlt
  rw [hcard] at hlt
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hsub : ({dist x y, dist x z, dist y z} : Finset ℝ) ⊆ distanceSet ({x, y, z} : Finset X) := by
    intro d hd
    simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl
    · exact ⟨(x, y), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hxy⟩, rfl⟩
    · exact ⟨(x, z), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hxz⟩, rfl⟩
    · exact ⟨(y, z), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hyz⟩, rfl⟩
  have hlt3 : ({dist x y, dist x z, dist y z} : Finset ℝ).card < 3 := by
    have h1 := Finset.card_le_card hsub
    change (distanceSet ({x, y, z} : Finset X)).card < 3 at hlt
    omega
  by_cases h1 : dist x y = dist x z
  · exact ⟨x, by simp, y, by simp, z, by simp, hxy, hxz, hyz, h1⟩
  · by_cases h2 : dist x y = dist y z
    · exact ⟨y, by simp, x, by simp, z, by simp, hxy.symm, hyz, hxz, by rw [dist_comm, h2]⟩
    · by_cases h3 : dist x z = dist y z
      · exact ⟨z, by simp, x, by simp, y, by simp, hxz.symm, hyz.symm, hxy,
          by rw [dist_comm z x, dist_comm z y, h3]⟩
      · have h3card : ({dist x y, dist x z, dist y z} : Finset ℝ).card = 3 :=
          Finset.card_eq_three.mpr ⟨dist x y, dist x z, dist y z, h1, h2, h3, rfl⟩
        omega
