import OMAStatements.S_mo_92455
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{ toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
            invFun := fun q => q.1.prodMk q.2
            left_inv := fun p => ContinuousMap.ext fun t => rfl
            right_inv := fun q => Prod.ext (ContinuousMap.ext fun t => rfl) (ContinuousMap.ext fun t => rfl) },
    fun p t => rfl⟩
