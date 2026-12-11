import OMAStatements.S_mo_137659

/-! Whole problem `mo-137659`: the zero set of `(x²-1)² + (y²-1)²` over the reals is exactly the
four sign points. -/

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  obtain ⟨a, b⟩ := q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h1 : a ^ 2 = 1 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
    have h2 : b ^ 2 = 1 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
    rcases sq_eq_one_iff.mp h1 with h1' | h1' <;> rcases sq_eq_one_iff.mp h2 with h2' | h2' <;>
      simp [h1', h2']
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals (rw [h1, h2]; norm_num)