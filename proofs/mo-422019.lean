import OMAStatements.S_mo_422019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  refine ⟨fun X Y f => ∀ V : CategoryTheory.MorphismProperty C,
      OMA.S_mo_422019.IsHomotopical V → W₁ ≤ V → W₂ ≤ V → V f,
    And.intro ?_ ?_, ?_, ?_, ?_⟩
  · intro X V hV _ _
    exact hV.1 X
  · intro X₀ X₁ X₂ X₃ f g h hfg hgh
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V hV h1 h2
      exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).1
    · intro V hV h1 h2
      exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.1
    · intro V hV h1 h2
      exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.1
    · intro V hV h1 h2
      exact (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.2
  · intro X Y f hf V hV h1 h2
    exact h1 f hf
  · intro X Y f hf V hV h1 h2
    exact h2 f hf
  · intro V hV h1 h2 X Y f hf
    exact hf V hV h1 h2
