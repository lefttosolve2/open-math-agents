import OMAStatements.S_mo_413968

namespace OMA.P_mo_413968

theorem solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
    ← Real.exp_nat_mul]
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : c + (2 : ℕ) * (-c / 2) = 0 := by push_cast; ring
  rw [h0, Real.exp_zero, one_mul]

end OMA.P_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main :=
  OMA.P_mo_413968.solution
