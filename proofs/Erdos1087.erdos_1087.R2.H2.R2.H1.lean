import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X _ S hS hlt
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have hx : x ∈ ({x, y, z} : Finset X) := by simp
  have hy : y ∈ ({x, y, z} : Finset X) := by simp
  have hz : z ∈ ({x, y, z} : Finset X) := by simp
  have h1 : dist x y ≠ dist x z := hcon x hx y hy z hz hxy hxz hyz
  have h2 : dist x y ≠ dist y z := by
    have := hcon y hy x hx z hz hxy.symm hyz hxz
    rwa [dist_comm y x] at this
  have h3 : dist x z ≠ dist y z := by
    have := hcon z hz x hx y hy hxz.symm hyz.symm hxy
    rwa [dist_comm z x, dist_comm z y] at this
  have hsub : ({dist x y, dist x z, dist y z} : Finset ℝ) ⊆ distanceSet ({x, y, z} : Finset X) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    unfold distanceSet
    rw [Finset.mem_image]
    rcases hd with rfl | rfl | rfl
    · exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    · exact ⟨(x, z), Finset.mem_offDiag.mpr ⟨hx, hz, hxz⟩, rfl⟩
    · exact ⟨(y, z), Finset.mem_offDiag.mpr ⟨hy, hz, hyz⟩, rfl⟩
  have h3card : ({dist x y, dist x z, dist y z} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩
  have := Finset.card_le_card hsub
  rw [h3card] at this
  rw [hS] at hlt
  unfold distinctDistances at hlt
  have : Nat.choose 3 2 = 3 := by decide
  omega
