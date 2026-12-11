import OMAStatements.S_mo_472112

open OMA.S_mo_472112

theorem OMA.solution : type_of% @OMA.S_mo_472112.main := fun p d hd a ha P evalTop => by
  rw [show topPart (2 * d - 1) P = 0 from Finset.sum_eq_zero fun e he => absurd (Finset.mem_filter.1 he).2 (by unfold pontryaginDegree; omega), map_zero]
