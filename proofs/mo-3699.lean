import OMAStatements.S_mo_3699

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · apply (le_div_iff₀ hθ).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hθ.ne', ← Real.cos_sub]
    exact Real.cos_le_one (φ - θ)
  · intro hφ
    apply (eq_div_iff hφ.ne').2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hφ.ne']
    simpa only [pow_two] using Real.cos_sq_add_sin_sq φ
