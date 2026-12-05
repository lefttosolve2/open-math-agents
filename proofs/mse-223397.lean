import OMAStatements.S_mse_223397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_223397.main := by
  exact ⟨fun a b => measurableSet_Ioo, fun s hs => hs.measurableSet,
    (Set.countable_range _).measurableSet, (Set.countable_range _).measurableSet.compl⟩
