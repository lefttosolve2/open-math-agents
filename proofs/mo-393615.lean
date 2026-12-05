import OMAStatements.S_mo_393615
import Mathlib

open CategoryTheory CategoryTheory.Limits
universe u v w

private theorem T (C : Type w) [Category.{v} C] (S : C) (hs : ∀ Y : C, Small.{u} (S ⟶ Y)) (a b : S ⟶ S) (hab : a ≠ b) (hp : HasProduct (fun _ : (Σ i : Type u, i) => S)) : False := by
  classical
  have := hs (∏ᶜ fun _ : (Σ i : Type u, i) => S)
  refine Function.cantor_injective (fun s : Set (Σ i : Type u, i) => (⟨Shrink _, equivShrink _ (Pi.lift fun i => if i ∈ s then a else b)⟩ : Σ i : Type u, i)) fun s t h => ?_
  have e := (equivShrink _).injective (eq_of_heq (Sigma.mk.inj h).2)
  ext i
  have := congrArg (· ≫ Pi.π _ i) e
  simp only [Pi.lift_π] at this
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [hab.symm]

theorem OMA.solution : type_of% @OMA.S_mo_393615.main := fun C _ S hs ⟨a, b, hab⟩ => T C S hs a b hab
