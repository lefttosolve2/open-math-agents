import OMAStatements.S_mo_55954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_55954.main := by
  intro A inst
  let f := WeakDual.gelfandTransform ℂ A
  let g : A →⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) :=
    { toAlgHom := f
      map_star' := by
        intro x
        exact gelfandTransform_map_star x }
  have hg : Function.Bijective g := by
    dsimp [g, f]
    exact gelfandTransform_bijective A
  exact ⟨StarAlgEquiv.ofBijective g hg⟩
