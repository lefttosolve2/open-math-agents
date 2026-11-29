import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2
import Mathlib

open SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2.H2 := by
  classical
  intro V T hT A B D
  refine ⟨fun x z => if h : ∃ y, (x, y, z) ∈ T then A (x, h.choose, z) else 1,
    fun y z => if h : ∃ x, (x, y, z) ∈ T then B (h.choose, y, z) else 1,
    fun x y => if h : ∃ z, (x, y, z) ∈ T then D (x, y, h.choose) else 1, ?_⟩
  intro x y z hxyz
  refine ⟨?_, ?_, ?_⟩
  · have h : ∃ y, (x, y, z) ∈ T := ⟨y, hxyz⟩
    have e : h.choose = y := hT.inj₁ h.choose_spec hxyz
    simp only [dif_pos h, e]
  · have h : ∃ x, (x, y, z) ∈ T := ⟨x, hxyz⟩
    have e : h.choose = x := hT.inj₀ h.choose_spec hxyz
    simp only [dif_pos h, e]
  · have h : ∃ z, (x, y, z) ∈ T := ⟨z, hxyz⟩
    have e : h.choose = z := hT.inj₂ h.choose_spec hxyz
    simp only [dif_pos h, e]
