import OMAStatements.S_mo_375913

theorem OMA.solution : type_of% @OMA.S_mo_375913.main := by
  intro k n _ _ hn
  have h : {f : Fin k → ℕ | ∏ i, f i = n} = ↑(Nat.finMulAntidiag k n) := by
    ext f
    simp [Nat.mem_finMulAntidiag, hn.ne_zero]
  rw [h, Set.ncard_coe_finset, Nat.card_finMulAntidiag_of_squarefree hn,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
