-- Upstream: statements/mo-414822.lean (declaration OMA.S_mo_414822.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_414822
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_414822

theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  let e : Operation K H ≃ H.obj (op (∏ᶜ K)) :=
  { toFun := fun t => t.val _ (Pi.π K)
    invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, fun X Y f a => by
        have hf : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by
          apply Pi.hom_ext; intro i; simp
        beta_reduce
        rw [hf, op_comp, FunctorToTypes.map_comp_apply]⟩
    left_inv := fun t => by
      apply Subtype.ext; funext X a
      have h := t.property X (∏ᶜ K) (Pi.lift a) (Pi.π K)
      simp only [Pi.lift_π] at h
      exact h.symm
    right_inv := fun c => by
      show H.map (Pi.lift (Pi.π K)).op c = c
      have hid : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by
        apply Pi.hom_ext; intro i; simp
      rw [hid, op_id, H.map_id]; rfl }
  exact ⟨e, fun t => rfl, fun c X a => rfl⟩
