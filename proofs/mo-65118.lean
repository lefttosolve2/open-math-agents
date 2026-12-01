import OMAStatements.S_mo_65118
import Mathlib

/-!
`(A^n)_{u,v}` counts the walks of length `n` from `u` to `v`
(`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`), which split into paths and non-paths; the
paths of length `n` are exactly the members of the filtered `finsetWalkLength`.
-/

open OMA.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.card_set_walk_length_eq]
    unfold simplePathCount repeatedWalkCount
    exact (Finset.card_filter_add_card_filter_not _).symm
  · unfold simplePathCount
    refine (Fintype.card_of_subtype _ (fun w => ?_)).symm
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
    exact and_comm
