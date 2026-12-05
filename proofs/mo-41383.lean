import OMAStatements.S_mo_41383
import Mathlib

/-!
Counterexample: `C = Bool` with its order category, `A = Bool`, `f` constant `false`, `g = id`.
In `InducedCategory Bool f` all hom-sets are nonempty, while in `InducedCategory Bool id` there is
no morphism from `true` to `false`. An equivalence would transport a morphism between the
preimages of `true` and `false` into a morphism `true ⟶ false`, i.e. `true ≤ false`.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41383.main) := by
  intro h
  obtain ⟨e⟩ := h Bool Bool (fun _ => false) id (fun a => homOfLE (by cases a <;> decide))
  let T : InducedCategory Bool (id : Bool → Bool) := true
  let Fa : InducedCategory Bool (id : Bool → Bool) := false
  let m : e.inverse.obj T ⟶ e.inverse.obj Fa := InducedCategory.homMk (𝟙 (false : Bool))
  let k : T ⟶ Fa := e.counitInv.app T ≫ e.functor.map m ≫ e.counit.app Fa
  exact absurd (leOfHom k.hom) (by decide)
