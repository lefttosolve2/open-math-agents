import OMAStatements.S_mo_239166

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_insert,
    Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num
  ring
