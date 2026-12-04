import OMAStatements.S_mo_449366

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw hs
  simpa [smul_eq_mul] using
    hf.map_sum_le (t := Finset.univ) (fun i _ => hw i) hs (fun i _ => Set.mem_univ (x i))
