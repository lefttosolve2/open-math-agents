import OMAStatements.S_arxiv_2110_14600
import Mathlib

open OMA.S_arxiv_2110_14600

theorem OMA.lift_aux {V : Type} (σ : Equiv.Perm V) (v : V → ℤ) (hv : ∀ i, v (σ i) = v i)
    (a b : V) (h : Relation.EqvGen (fun i j => σ i = j) a b) : v a = v b := by
  induction h with
  | rel x y hxy => rw [← hxy, hv]
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600.main := by
  intro V _ σ _
  refine ⟨{ toFun := fun w => ⟨fun i => w (Quotient.mk (orbitSetoid σ) i), fun i =>
              congrArg w (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)))⟩
            invFun := fun v => Quotient.lift (s := orbitSetoid σ) v.1
              (fun a b h => OMA.lift_aux σ v.1 v.2 a b h)
            left_inv := fun w => funext fun q => Quotient.inductionOn q (fun _ => rfl)
            right_inv := fun v => Subtype.ext rfl
            map_add' := fun _ _ => rfl }, fun w i => rfl⟩
