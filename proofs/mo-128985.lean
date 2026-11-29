import OMAStatements.S_mo_128985
import Mathlib

open OMA.S_mo_128985 in
theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y z => ?_, fun x => ?_⟩
  · unfold d
    positivity
  · unfold d
    rw [abs_sub_comm]
  · unfold d
    have := abs_sub_le x y z
    linarith [abs_nonneg (x - y)]
  · unfold d
    simp
