import OMAStatements.S_mo_283633
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.Aux_mo_283633
open OMA.S_mo_283633

abbrev idB : Bimonad (Type u) where
  toFunctor := 𝟭 _
  η := 𝟙 _
  μ := 𝟙 _
  ε := 𝟙 _
  δ := 𝟙 _
  distributive := 𝟙 _
  distributive_unit := by intro X; rfl
  distributive_counit := by intro X; rfl
  distributive_mul := by intro X; rfl
  distributive_comul := by intro X; rfl
  unit_counit := by intro X; rfl
  mul_counit := by intro X; rfl
  unit_comul := by intro X; rfl
  mul_comul := by intro X; rfl

end OMA.Aux_mo_283633

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  refine ⟨OMA.Aux_mo_283633.idB, ?_, ?_, ?_, ?_⟩
  · exact (inferInstance : PreservesFiniteLimits (𝟭 (Type _)))
  · exact (inferInstance : PreservesFiniteColimits (𝟭 (Type _)))
  · exact inferInstance
  · exact inferInstance
