import OMAStatements.S_mo_319686

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := fun S _ q hq hdvd hqS =>
  hq.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (Finset.dvd_prod_of_mem _ hqS)).1 (by rwa [add_comm] at hdvd)))
