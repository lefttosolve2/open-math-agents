import OMAStatements.S_mo_449918

theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  constructor
  · intro t ht t' ht' P hP ⟨s, u, hEq, hlt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rcases hP with rfl | rfl | rfl <;>
      · simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hEq
        nlinarith
  · intro t ht t' ht' P hP ⟨s, u, hEq, hlt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rcases hP with rfl | rfl | rfl <;>
      · simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hEq
        nlinarith
