import OMAStatements.S_mo_283633
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_283633

universe u

def mo283633Id : Bimonad (Type u) :=
  { Monad.id (Type u), Comonad.id (Type u) with
    distributive := 𝟙 _
    distributive_unit := fun _ => rfl
    distributive_counit := fun _ => rfl
    distributive_mul := fun _ => rfl
    distributive_comul := fun _ => rfl
    unit_counit := fun _ => rfl
    mul_counit := fun _ => rfl
    unit_comul := fun _ => rfl
    mul_comul := fun _ => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  refine ⟨mo283633Id, ?_, ?_, ?_, ?_⟩
  · change PreservesFiniteLimits (𝟭 (Type _)); infer_instance
  · change PreservesFiniteColimits (𝟭 (Type _)); infer_instance
  · change PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type _) (Type _) (Type _)).obj (𝟭 (Type _)))
    infer_instance
  · change PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type _) (Type _) (Type _)).obj (𝟭 (Type _)))
    infer_instance
