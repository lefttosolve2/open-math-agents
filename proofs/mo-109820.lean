import OMAStatements.S_mo_109820
import Mathlib

/-!
The arrows from `A` to `B` are the maps between the carriers that preserve the relations of
length `s`. The identity map preserves them, and so does a composite of two such maps. Identities
and composition are those of functions, so the category laws hold by definition, and the required
bijection is the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109820.main := by
  intro s
  refine ⟨{ Hom := fun A B => {f : A.carrier → B.carrier // OMA.S_mo_109820.Preserves s f}
            id := fun A => ⟨id, fun _ _ _ h => h⟩
            comp := fun f g => ⟨g.val ∘ f.val,
              fun sign x y h => g.property sign _ _ (f.property sign x y h)⟩
            id_comp := fun _ => rfl
            comp_id := fun _ => rfl
            assoc := fun _ _ _ => rfl },
    fun A B => Equiv.refl _, fun A => rfl, fun A B D f g => rfl⟩
