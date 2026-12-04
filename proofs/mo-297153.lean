import OMAStatements.S_mo_297153

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  rw [Finset.sum_range_succ', pow_zero, pow_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, pow_succ']
