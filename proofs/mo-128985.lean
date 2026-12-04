import OMAStatements.S_mo_128985
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => by positivity, fun x y => by rw [dist_comm], fun x y z => ?_, fun x => by simp⟩
  linarith [dist_triangle x y z]
