import OMAStatements.S_mo_283300

open OMA.S_mo_283300

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_283300.main := by
  intro P _ _ _ p _ _ w _ h
  classical
  rw [inclusion_exclusion_sum_biUnion]
  apply sum_congr rfl
  intro t _
  have he : t.1.inf' (mem_filter.1 t.2).2 containsAll =
      containsAll (t.1.biUnion id) := by
    ext q
    simp [containsAll]
  rw [he, h]
  simp
