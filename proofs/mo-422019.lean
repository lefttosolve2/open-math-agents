import OMAStatements.S_mo_422019
import Mathlib

namespace OMA.S_mo_422019

open CategoryTheory

theorem sol : ∀ {C : Type*} [Category C] (W₁ W₂ : MorphismProperty C),
    ¬ W₁ ≤ W₂ → ¬ W₂ ≤ W₁ →
    IsHomotopical W₁ → IsHomotopical W₂ →
    ∃ W : MorphismProperty C, IsHomotopical W ∧ W₁ ≤ W ∧ W₂ ≤ W ∧
      ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → W ≤ V := by
  intro C _ W₁ W₂ _ _ _ _
  refine ⟨fun X Y f => ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → V f,
    ⟨fun X V hV _ _ => hV.1 X, ?_⟩, fun X Y f hf V _ h1 _ => h1 f hf,
    fun X Y f hf V _ _ h2 => h2 f hf, fun V hV h1 h2 X Y f hf => hf V hV h1 h2⟩
  intro X₀ X₁ X₂ X₃ f g h hfg hgh
  exact ⟨fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.2⟩

end OMA.S_mo_422019

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := OMA.S_mo_422019.sol
