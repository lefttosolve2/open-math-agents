import OMAStatements.S_mo_282404

/- Distribute both sides into double sums of V i j * v j * w i and swap the order of summation. -/

theorem OMA.solution : type_of% @OMA.S_mo_282404.main := by
  intro n V w v
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring
