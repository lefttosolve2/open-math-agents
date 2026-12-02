import OMAStatements.S_mo_25588
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  let X : Cat.{0,0} := Cat.of (Discrete PEmpty.{1})
  refine ⟨X, X, 𝟭 X, 𝟭 X, ⟨Adjunction.id⟩, Monad.id X, 𝟙 _, fun T' q => ?_⟩
  have hX : ∀ x : X, False := fun x => PEmpty.elim x.as
  refine ⟨{ toNatTrans := { app := fun x => (hX x).elim, naturality := fun x => (hX x).elim }
            app_η := fun x => (hX x).elim
            app_μ := fun x => (hX x).elim }, ?_, ?_⟩
  · ext x; exact (hX x).elim
  · intro t _
    ext x; exact (hX x).elim
