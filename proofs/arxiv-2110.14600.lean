import OMAStatements.S_arxiv_2110_14600
import Mathlib

/-!
A function on orbits pulls back to a σ-invariant function on vertices (each i is related to σ i).
Conversely an invariant function is constant along the generating relation, hence along its
equivalence closure, so it descends to the quotient. Both composites are the identity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600.main := by
  intro V _ σ _
  refine ⟨{ toFun := fun w => ⟨fun i => w (Quotient.mk _ i), fun i =>
              congrArg w (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel i (σ i) rfl)))⟩
            invFun := fun u => Quotient.lift (u : V → ℤ) (by
              intro a b h
              have h' : Relation.EqvGen (fun i j => σ i = j) a b := h
              clear h
              induction h' with
              | rel x y hxy => rw [← hxy]; exact (u.2 x).symm
              | refl => rfl
              | symm x y _ ih => exact ih.symm
              | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2)
            left_inv := fun w => funext fun q => Quotient.inductionOn q fun _ => rfl
            right_inv := fun u => Subtype.ext (funext fun _ => rfl)
            map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl) }, fun _ _ => rfl⟩
