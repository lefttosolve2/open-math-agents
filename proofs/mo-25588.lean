import OMAStatements.S_mo_25588
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  let X : Cat.{0,0} := Cat.of (Discrete PUnit.{1})
  have hs : ∀ (a b : X), Subsingleton (a ⟶ b) := fun a b => by
    exact ⟨fun f g => by rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl⟩
  refine ⟨X, X, 𝟭 _, 𝟭 _, ⟨Adjunction.id⟩, Monad.id X, 𝟙 _, fun T' q => ?_⟩
  refine ⟨{ toNatTrans := q, app_η := fun _ => (hs _ _).elim _ _, app_μ := fun _ => (hs _ _).elim _ _ }, ?_, ?_⟩
  · ext; exact (hs _ _).elim _ _
  · intro t _; ext; exact (hs _ _).elim _ _
