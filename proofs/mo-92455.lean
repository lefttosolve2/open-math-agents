import OMAStatements.S_mo_92455
import Mathlib

open scoped ContinuousMap
open OMA.S_mo_92455 in
theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨⟨fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p),
    fun q => q.1.prodMk q.2, fun p => ?_, fun q => ?_⟩, fun p t => rfl⟩
  · ext t <;> rfl
  · rfl
