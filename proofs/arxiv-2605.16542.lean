import OMAStatements.S_arxiv_2605_16542

open OMA.S_arxiv_2605_16542 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16542.main := fun n => by
  rw [triangularNumber, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]
