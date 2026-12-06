import OMAStatements.S_arxiv_1809_05982

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05982.main := by
  intro R _ I l η t ht hη
  have heq : (1 + t) ^ 2 - (1 + l - η) * (1 + t) + l = l * t ^ 2 := by
    rw [hη]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, pow_two, pow_two]
  exact Ideal.mul_mem_left (I * I) l (Ideal.mul_mem_mul ht ht)
