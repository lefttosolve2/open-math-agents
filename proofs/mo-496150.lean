import OMAStatements.S_mo_496150

theorem OMA.solution : type_of% @OMA.S_mo_496150.main := by
  intro G _ v hv_mul hv_inv hv_pow p hp a n c
  have hpow : v (p ^ (-(a + n))) = -(a + n) := by
    rw [hv_pow, hp, mul_one]
  constructor
  · intro hc
    refine ⟨(p ^ (-(a + n)))⁻¹ * c, ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [hv_mul, hv_inv, hpow, ← hc, neg_add_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [hv_mul, hpow, hu, add_zero]
