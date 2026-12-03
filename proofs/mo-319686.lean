import OMAStatements.S_mo_319686

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S _ q hq hd hqS
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
  rw [add_comm] at hd
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hd
  exact hq.ne_one (Nat.dvd_one.mp h2)
