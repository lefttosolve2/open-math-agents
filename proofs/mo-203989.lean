import OMAStatements.S_mo_203989

open OMA.S_mo_203989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203989.main) := by
  intro h
  have hpos : 0 < intersection (![1, -3, 2, 0, 0, 0, 0, 0, 0, 0] : HomologyClass) boundaryClass := by
    norm_num [intersection, boundaryClass, Fin.sum_univ_succ]
  have hcontra := h (![1, -3, 2, 0, 0, 0, 0, 0, 0, 0] : HomologyClass) hpos
  norm_num [intersection, boundaryClass, firstChernDual, Fin.sum_univ_succ] at hcontra
