import OMAStatements.S_mo_422019
import Mathlib
open OMA.S_mo_422019 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  let W : MorphismProperty C := fun X Y f =>
    ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → V f
  refine ⟨W, ⟨fun X V hV _ _ => hV.1 X, ?_⟩, ?_, ?_, ?_⟩
  · intro X₀ X₁ X₂ X₃ f g h hfg hgh
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V hV h1 h2; exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).1
    · intro V hV h1 h2; exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.1
    · intro V hV h1 h2; exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.1
    · intro V hV h1 h2; exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.2
  · intro X Y f hf V _ h1 _; exact h1 _ hf
  · intro X Y f hf V _ _ h2; exact h2 _ hf
  · intro V hV h1 h2 X Y f hf; exact hf V hV h1 h2
