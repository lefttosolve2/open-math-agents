import OMAStatements.S_mo_41837

/-! Disproof of the opening-bid conjecture as formalized.
With one prize (n = 1, p = 1) and budgets 2, the opening bid 2 wins outright: the second player
cannot bid above 2, so the first player buys the only prize and ends one point ahead.
The bid 2 is neither p = 1 nor p - 1 = 0. Over-bidding with spare money is not excluded by the
statement; the MathOverflow answer https://mathoverflow.net/a/41865 also reports a non-degenerate
counterexample (n = 10, m = 28, permutation 10,1,2,...,9, winning bid 8). -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have key := h 1 2 1 [] 2 (by decide) le_rfl (by decide)
  omega
