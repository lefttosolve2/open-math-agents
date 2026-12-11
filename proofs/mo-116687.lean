import OMAStatements.S_mo_116687

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := fun p _ a b => by
  split_ifs with h
  · subst h; exact Finset.card_eq_one.2 ⟨a, by ext; simp [sub_eq_zero, eq_comm]⟩
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => h ((sub_eq_zero.1 hx.1).trans (sub_eq_zero.1 hx.2).symm))
