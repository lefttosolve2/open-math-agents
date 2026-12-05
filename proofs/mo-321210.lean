import OMAStatements.S_mo_321210

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro R _ n A B
  refine ⟨charpoly_transpose A, charpoly_mul_comm A B, ?_, ?_⟩
  · intro P
    rw [charpoly_mul_comm (P.val * A) P.inv, ← mul_assoc, P.inv_val, one_mul]
  · intro hA
    rw [reverse_charpoly]
    simpa using charpoly_inv A hA
