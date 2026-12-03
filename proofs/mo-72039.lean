import OMAStatements.S_mo_72039

namespace OMA.P_mo_72039

theorem solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hd : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -1 := by
    calc t * (z - (1 - u) / t) = -(z - (1 - u) / t)⁻¹ * (z - (1 - u) / t) := congrArg (· * _) h
      _ = -1 := by rw [neg_mul, inv_mul_cancel₀ hd]
  field_simp [ht, hz] at h1 ⊢
  linear_combination h1

end OMA.P_mo_72039

theorem OMA.solution : type_of% @OMA.S_mo_72039.main :=
  OMA.P_mo_72039.solution
