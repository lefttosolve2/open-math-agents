import OMAStatements.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ h
  constructor
  · have h1 : ((-1 : Rˣ) : R) = ((1 : Rˣ) : R) := congrArg Units.val (h (-1))
    simp only [Units.val_neg, Units.val_one] at h1
    have h2 : (2:R) = 0 := by
      calc (2:R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [h1]
        _ = 0 := add_neg_cancel 1
    exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    obtain ⟨z, hz⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson x hx
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    have hzx : z * x ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.mul_mem_left _ z hx
    have hz' : z = -(z*x) + 1 := by
      have : z * x + z = 1 := by rw [← hz]; noncomm_ring
      rw [← this]; abel
    obtain ⟨w, hw⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (-(z*x)) (neg_mem hzx)
    rw [Ideal.mem_bot, sub_eq_zero, ← hz'] at hw
    have hwx : w = x + 1 := by
      calc w = w * (z*(x+1)) := by rw [hz, mul_one]
        _ = (w*z)*(x+1) := by rw [mul_assoc]
        _ = x+1 := by rw [hw, one_mul]
    have hxz : (x+1)*z = 1 := by rw [← hwx, hw]
    have hu := h ⟨x+1, z, hxz, hz⟩
    have : x + 1 = 1 := congrArg Units.val hu
    simpa using this
