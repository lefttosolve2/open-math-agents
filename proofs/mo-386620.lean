import OMAStatements.S_mo_386620

open OMA.S_mo_386620 in
theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    simp only [omega, sub_mul, Matrix.trace_sub, sub_self, zero_mul, Matrix.trace_zero]
    have t := Matrix.trace_mul_cycle A B C
    have u := Matrix.trace_mul_cycle C B A
    have v := Matrix.trace_mul_cycle A B A
    have w := Matrix.trace_mul_cycle B C A
    grind [Matrix.mul_assoc, Matrix.trace_mul_cycle]
  · refine ⟨Matrix.single 0 1 1, Matrix.single 1 2 1, Matrix.single 2 0 1, ?_⟩
    norm_num [omega,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.sub_apply,Matrix.single, Fin.sum_univ_three] <;> simp +decide <;> norm_num
