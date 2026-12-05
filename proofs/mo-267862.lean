import OMAStatements.S_mo_267862
import Mathlib
open OMA.S_mo_267862 in
theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, !![1, 0, 0; 0, 1, 1; 0, 0, 1],
    !![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1], ?_⟩
  unfold InBoth Upper
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | decide +kernel
    | (ext i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    | (intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide))
