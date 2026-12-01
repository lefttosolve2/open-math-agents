import OMAStatements.S_mo_476039
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated CategoryTheory.MorphismProperty in
theorem OMA.solution : type_of% @OMA.S_mo_476039.main := by
  intro T _ _ _ _ _ _ _ D _
  constructor
  · intro Z M Y t g ht
    obtain ⟨ψ, hψ⟩ := LeftFraction.exists_rightFraction (W := D.trW) (LeftFraction.mk g t ht)
    exact ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hψ.symm⟩
  · intro W Z M s h hs
    obtain ⟨ψ, hψ⟩ := RightFraction.exists_leftFraction (W := D.trW) (RightFraction.mk s hs h)
    exact ⟨ψ.Y', ψ.s, ψ.f, ψ.hs, hψ⟩
