import OMAStatements.S_mo_283130
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨fun K V W _ _ _ _ _ f n => ⟨fun v v' => ?_, fun vs => ?_⟩,
    fun K V W _ _ _ _ _ m n b c => ⟨fun A => ?_, fun f => ?_⟩⟩
  · exact TensorProduct.map_tmul f f v v'
  · exact exteriorPower.map_apply_ιMulti _ _
  · exact (LinearMap.toMatrix b c).bijective.existsUnique A
  · exact LinearMap.toMatrix_transpose f
