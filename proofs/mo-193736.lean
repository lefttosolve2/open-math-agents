import OMAStatements.S_mo_193736
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hfib
  obtain ⟨u, hu, huniq⟩ := hπ.2 Z τ hτ.1
  obtain ⟨u', hu', hu'niq⟩ := hτ.2 Y π hπ.1
  have h1 : u ≫ u' = 𝟙 Y := by
    apply (hπ.2 Y π hπ.1).unique
    · rw [← Category.assoc, hu, hu']
    · exact Category.comp_id π
  have h2 : u' ≫ u = 𝟙 Z := by
    apply (hτ.2 Z τ hτ.1).unique
    · rw [← Category.assoc, hu', hu]
    · exact Category.comp_id τ
  refine ⟨fun T hT x y => ?_, ⟨⟨u, u', h1, h2⟩, hu, fun e' he' => ?_⟩⟩
  · rw [← hfib T hT x y]
    constructor
    · intro h
      rw [← hu, ← Category.assoc, h, Category.assoc]
    · intro h
      rw [← hu', ← Category.assoc, h, Category.assoc]
  · exact Iso.ext (huniq e'.hom he')
