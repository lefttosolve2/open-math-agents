import OMAStatements.S_mo_155506

open OMA.S_mo_155506 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have hc : y₁ * y₂ = y₂ * y₁ := by
    ext m
    simp only [Equiv.Perm.mul_apply, y₁, y₂, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have h2 : MonoidAlgebra.of ℚ _ (y₁ * s₁) = MonoidAlgebra.of ℚ _ (s₁ * y₁) := by
    have h' := h
    simp only [x₁, x₂, mul_add, add_mul, ← map_mul] at h'
    rw [hc] at h'
    exact add_left_cancel h'
  have h3 := MonoidAlgebra.of_injective h2
  have h4 := congrArg (fun p : Equiv.Perm ℤ => p 0) h3
  simp only [Equiv.Perm.mul_apply, y₁, s₁, Equiv.coe_fn_mk] at h4
  norm_num at h4
