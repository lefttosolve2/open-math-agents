import OMAStatements.S_mo_254397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h q target
  have e := fun c => congrArg (fun f => f c)
    (congrArg (fun φ => CategoryTheory.ConcreteCategory.hom φ)
      (HomologicalComplex.homologyπ_naturality q n))
  simp only [CategoryTheory.ConcreteCategory.comp_apply] at e
  exact (e c₁).symm.trans ((congrArg _ h).trans (e c₂))
