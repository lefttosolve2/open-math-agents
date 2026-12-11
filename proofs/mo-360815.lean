import OMAStatements.S_mo_360815

open OMA.S_mo_360815 in
theorem OMA.solution : type_of% @OMA.S_mo_360815.main := fun S => by
  classical
  refine ⟨fun a b c => if ((a^2 - b^2 + 1)/2, (a^2 - c^2 + 1)/2) ∈ S then 0 else 1, ?_⟩
  ext ⟨x,y⟩
  simp (disch := positivity) only [Set.mem_setOf_eq, distance, sub_zero, Real.sq_sqrt]
  ring_nf <;> simp
