import OMAStatements.S_mo_418008

open OMA.S_mo_418008

theorem OMA.solution : type_of% @OMA.S_mo_418008.main := ⟨fun r s => by simp [boxed], fun r s t => by
  simp only [boxed, Finset.prod_range_succ, Finset.prod_mul_distrib]
  field_simp⟩
