import OMAStatements.S_mo_324068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p h1 h2 H _
  have key : ∀ σ : H, (σ : X ≃ᵢ X) = 1 := by
    intro σ
    have hq : (fun i => (σ : X ≃ᵢ X) (p i)) = p :=
      h1 _ (fun i j => (σ : X ≃ᵢ X).dist_eq _ _)
    ext x
    show (σ : X ≃ᵢ X) x = x
    apply h2
    intro i
    have hi : (σ : X ≃ᵢ X) (p i) = p i := congrFun hq i
    calc dist ((σ : X ≃ᵢ X) x) (p i) = dist ((σ : X ≃ᵢ X) x) ((σ : X ≃ᵢ X) (p i)) := by rw [hi]
      _ = dist x (p i) := (σ : X ≃ᵢ X).dist_eq _ _
  have hsub : Subsingleton H := by
    constructor
    intro a b
    exact Subtype.ext ((key a).trans (key b).symm)
  haveI : Nonempty H := ⟨1⟩
  haveI := hsub
  infer_instance