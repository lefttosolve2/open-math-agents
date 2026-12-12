import OMAStatements.S_mo_263348
import Mathlib

/-!
Let α : yoneda X ⟶ A.op ⋙ yoneda (A X) correspond under Yoneda to the identity of A X,
and η := e.hom ≫ α. For φ : yoneda (A X) ⟶ G, the Yoneda element of α ≫ A.op ◁ φ equals
the Yoneda element of φ. Hence φ ↦ α ≫ A.op ◁ φ is a composite of two Yoneda bijections,
and precomposing with the isomorphism e.hom keeps it bijective.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj X ⟶ A.op ⋙ yoneda.obj (A.obj X),
      yonedaEquiv α = 𝟙 (A.obj X) :=
    ⟨yonedaEquiv.symm (𝟙 (A.obj X)), Equiv.apply_symm_apply _ _⟩
  refine ⟨e.hom ≫ α, fun G => ?_⟩
  have key : ∀ φ : yoneda.obj (A.obj X) ⟶ G,
      yonedaEquiv (α ≫ Functor.whiskerLeft A.op φ) = yonedaEquiv φ := by
    intro φ
    rw [yonedaEquiv_comp, hα, yonedaEquiv_apply]
    rfl
  constructor
  · intro φ φ' h
    have h' : e.hom ≫ α ≫ Functor.whiskerLeft A.op φ =
        e.hom ≫ α ≫ Functor.whiskerLeft A.op φ' := by
      simpa only [Category.assoc] using h
    have h'' := (cancel_epi e.hom).mp h'
    apply yonedaEquiv.injective
    rw [← key φ, ← key φ', h'']
  · intro ψ
    obtain ⟨x, hx⟩ : ∃ x : (A.op ⋙ G).obj (Opposite.op X), yonedaEquiv (e.inv ≫ ψ) = x :=
      ⟨_, rfl⟩
    refine ⟨(yonedaEquiv (X := A.obj X) (F := G)).symm x, ?_⟩
    simp only [Category.assoc]
    rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc]
    apply yonedaEquiv.injective
    rw [key, Equiv.apply_symm_apply, hx]
