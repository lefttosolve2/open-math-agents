import OMAStatements.S_mo_429191
open OMA.S_mo_429191
open CategoryTheory
universe v u
namespace OMAAux_S_mo_429191

theorem main_aux : ∀ (C : Type u) [Category.{v} C] [Small.{v} C] (X : C), Small.{v} (Sieve X)  := by
  intro C _ _ X
  haveI : Small.{v} (Σ Y : C, (Y ⟶ X)) := inferInstance
  let f : Sieve X → Set (Σ Y : C, (Y ⟶ X)) := fun S => {p | S p.2}
  have hf : Function.Injective f := by
    intro S T h
    apply Sieve.ext
    intro Y g
    exact Set.ext_iff.mp h ⟨Y, g⟩
  exact small_of_injective hf
end OMAAux_S_mo_429191

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by exact @OMAAux_S_mo_429191.main_aux
