import OMAStatements.S_mo_347636
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_347636.main := by
  intro C _ F σ h1 h2
  let μ : F ⋙ F ⟶ F :=
    { app := fun X => inv (σ.app (F.obj X))
      naturality := by
        intro X Y f
        simp only [Functor.comp_map, Functor.comp_obj]
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        have := σ.naturality (F.map f)
        simp only [Functor.id_map, Functor.id_obj] at this
        exact this.symm }
  refine ⟨{ toFunctor := F, η := σ, μ := μ, left_unit := ?_, right_unit := ?_, assoc := ?_ }, rfl, rfl, ?_⟩
  · intro X
    simp [μ]
    simp only [← h1 (F.obj X)]
  · intro X
    simp [μ]
  · intro X
    simp only [μ]
    rw [← h1 X]
    exact IsIso.hom_inv_id _
  · have hμ : ∀ X, IsIso (μ.app X) := fun X => by
      simp only [μ]; infer_instance
    exact NatIso.isIso_of_isIso_app μ
