import OMAStatements.S_mo_393615
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_393615.main := by
  classical
  intro C _ S _ ⟨a, b, hab⟩ _
  let e := equivShrink (S ⟶ ∏ᶜ fun _ : (Σ i : Type _, i) => S)
  refine Function.cantor_injective (fun T => (⟨_, e (Pi.lift fun i => if i ∈ T then a else b)⟩ : Σ i : Type _, i)) ?_
  intro T T' h
  ext i
  have := congrArg (· ≫ Pi.π _ i) (e.injective (eq_of_heq (Sigma.mk.inj h).2))
  simp only [Pi.lift_π] at this
  split_ifs at this <;> simp_all
