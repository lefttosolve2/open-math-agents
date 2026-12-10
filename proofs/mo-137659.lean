import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · intro h
    have h1 : (q.1 ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.2 ^ 2 - 1)]
    have h2 : (q.2 ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 ^ 2 - 1)]
    have e1 : q.1 ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1
    have e2 : q.2 ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h2
    have x2 : q.1 ^ 2 = 1 := by linarith
    have y2 : q.2 ^ 2 = 1 := by linarith
    have hx : q.1 = 1 ∨ q.1 = -1 := sq_eq_one_iff.mp x2
    have hy : q.2 = 1 ∨ q.2 = -1 := sq_eq_one_iff.mp y2
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left; exact Prod.ext hx hy
    · right; left; exact Prod.ext hx hy
    · right; right; left; exact Prod.ext hx hy
    · right; right; right; exact Prod.ext hx hy
  · intro h
    rcases h with h | h | h | h <;> · rw [h]; simp
