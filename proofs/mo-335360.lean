import OMAStatements.S_mo_335360

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  classical
  intro G _ _ _ n hn
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hn ⊢
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hn Fintype.card_pos)
  rw [Fintype.card_subtype, ← sum_card_orderOf_eq_card_pow_eq_one (G := G) hn0]
  calc
    _ = ∑ d ∈ n.divisors, Nat.totient d := ?_
    _ = n := Nat.sum_totient _
  exact Finset.sum_congr rfl fun d hd =>
    IsCyclic.card_orderOf_eq_totient (α := G) ((Nat.dvd_of_mem_divisors hd).trans hn)
