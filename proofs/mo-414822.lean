import OMAStatements.S_mo_414822
import Mathlib

open OMA.S_mo_414822 CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  refine ⟨{ toFun := fun t => t.val _ (Pi.π K)
            invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_⟩
  · intro X Y f a
    have h : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by
      apply Pi.hom_ext
      intro i
      simp
    dsimp only
    rw [h, op_comp, Functor.map_comp]
    rfl
  · intro t
    apply Subtype.ext
    funext X a
    change H.map (Pi.lift a).op (t.val _ (Pi.π K)) = t.val X a
    rw [← t.property]
    have h : (fun i => Pi.lift a ≫ Pi.π K i) = a := funext (fun i => by simp)
    rw [h]
  · intro c
    change H.map (Pi.lift (Pi.π K)).op c = c
    have h : Pi.lift (Pi.π K) = 𝟙 _ := by
      apply Pi.hom_ext
      intro i
      simp
    rw [h, op_id, CategoryTheory.Functor.map_id]
    rfl
  · intro t
    rfl
  · intro c X a
    rfl
