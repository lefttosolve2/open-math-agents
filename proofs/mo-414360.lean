import OMAStatements.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hU
  constructor
  · have hm : ((-1 : Rˣ) : R) = 1 := by rw [hU (-1)]; rfl
    simp only [Units.val_neg, Units.val_one] at hm
    have h2 : (2 : R) = 0 := by
      rw [← one_add_one_eq_two]
      nth_rewrite 2 [← hm]
      exact add_neg_cancel 1
    exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.1 hx) 1
    rw [Ideal.mem_bot] at hz
    have hzx : z * x ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.mul_mem_left _ z hx
    obtain ⟨z', hz'⟩ := (Ideal.mem_jacobson_iff.1 hzx) (-1)
    rw [Ideal.mem_bot] at hz'
    have e1 : z * (x + 1) = 1 := by
      rw [mul_add, mul_one]
      rw [mul_one] at hz
      exact sub_eq_zero.mp hz
    have e2 : z' * z = 1 := by
      have hzz : z = 1 - z * x := by
        rw [mul_one] at hz
        rw [eq_sub_iff_add_eq, add_comm]
        exact sub_eq_zero.mp hz
      have : z' * (-1) * (z * x) + z' = 1 := sub_eq_zero.mp hz'
      calc z' * z = z' * (1 - z * x) := by rw [← hzz]
        _ = z' * (-1) * (z * x) + z' := by noncomm_ring
        _ = 1 := this
    have e3 : z' = x + 1 := by
      calc z' = z' * (z * (x + 1)) := by rw [e1, mul_one]
        _ = (z' * z) * (x + 1) := by rw [mul_assoc]
        _ = x + 1 := by rw [e2, one_mul]
    have e4 : (x + 1) * z = 1 := by rw [← e3]; exact e2
    have hu := hU ⟨z, x + 1, e1, e4⟩
    have hz1 : z = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hz1, one_mul] at e1
    calc x = (x + 1) - 1 := by abel
      _ = 0 := by rw [e1, sub_self]
