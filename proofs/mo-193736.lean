import OMAStatements.S_mo_193736
import Mathlib

open CategoryTheory

namespace OMA.P193736
open OMA.S_mo_193736

theorem X : ∀ {C : Type*} [Category C] {D X Y Z : C}
    (geometric : C → Prop) (pr act : D ⟶ X) (π : X ⟶ Y) (τ : X ⟶ Z),
    CategoricalQuotient pr act π → CategoricalQuotient pr act τ →
    HasOrbitFibers geometric pr act τ →
      HasOrbitFibers geometric pr act π ∧ ∃! e : Y ≅ Z, π ≫ e.hom = τ := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hO
  obtain ⟨u, hu, huu⟩ := hπ.2 Z τ hτ.1
  obtain ⟨v, hv, hvu⟩ := hτ.2 Y π hπ.1
  have h1 : u ≫ v = 𝟙 Y := by
    obtain ⟨w, _, hw⟩ := hπ.2 Y π hπ.1
    rw [hw (u ≫ v) (by show π ≫ u ≫ v = π; rw [← Category.assoc, hu, hv]), hw (𝟙 Y) (by simp)]
  have h2 : v ≫ u = 𝟙 Z := by
    obtain ⟨w, _, hw⟩ := hτ.2 Z τ hτ.1
    rw [hw (v ≫ u) (by show τ ≫ v ≫ u = τ; rw [← Category.assoc, hv, hu]), hw (𝟙 Z) (by simp)]
  let e : Y ≅ Z := ⟨u, v, h1, h2⟩
  refine ⟨?_, ⟨e, hu, fun e' he' => Iso.ext (huu _ he')⟩⟩
  intro T hT x y
  rw [← hO T hT x y, ← hu, ← Category.assoc, ← Category.assoc]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg (fun k => k ≫ v) h
    simpa [Category.assoc, h1] using this

end OMA.P193736

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := @OMA.P193736.X
