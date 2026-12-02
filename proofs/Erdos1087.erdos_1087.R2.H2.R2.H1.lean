import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2
import Mathlib

/-! For three vertices, the set of pairwise distances is the set of three edge lengths. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  intro X _ S hS hdeg
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hS
  have hex {u v w : X} (hu : u ∈ ({a,b,c} : Finset X)) (hv : v ∈ ({a,b,c} : Finset X))
      (hw : w ∈ ({a,b,c} : Finset X)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (h : dist u v = dist u w) :
      ∃ x ∈ ({a,b,c} : Finset X), ∃ y ∈ ({a,b,c} : Finset X), ∃ z ∈ ({a,b,c} : Finset X),
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y = dist x z :=
    ⟨u,hu,v,hv,w,hw,huv,huw,hvw,h⟩
  by_cases h1 : dist a b = dist a c
  · exact hex (by simp) (by simp) (by simp) hab hac hbc h1
  by_cases h2 : dist a b = dist b c
  · exact hex (by simp) (by simp) (by simp) hab.symm hbc hac ((dist_comm b a).trans h2)
  by_cases h3 : dist a c = dist b c
  · exact hex (by simp) (by simp) (by simp) hac.symm hbc.symm hab
      ((dist_comm c a).trans (h3.trans (dist_comm b c)))
  exfalso
  have hdist : distanceSet ({a,b,c} : Finset X) = {dist a b, dist a c, dist b c} := by
    ext d
    simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨p,q⟩, ⟨hp,hq,hne⟩,rfl⟩
      simp only at hp hq hne ⊢
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        simp_all [dist_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(a,b), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩, rfl⟩
      · exact ⟨(a,c), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩, rfl⟩
      · exact ⟨(b,c), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩, rfl⟩
  rw [distinctDistances, hdist, hS] at hdeg
  have hd3 : ({dist a b, dist a c, dist b c} : Finset ℝ).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,h1,h2,h3,rfl⟩
  rw [hd3] at hdeg
  norm_num at hdeg
