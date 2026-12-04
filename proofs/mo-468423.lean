import OMAStatements.S_mo_468423

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hinv
  have he1 : e 1 = 1 := by
    have h11 : e 1 * e 1 = e 1 := by rw [← hmul, mul_one]
    have h0 : e 1 * (e 1 - 1) = 0 := by rw [mul_sub, mul_one, h11, sub_self]
    rcases mul_eq_zero.mp h0 with hzero | hone
    · exfalso
      obtain ⟨y, hy⟩ := e.surjective (1 : G)
      have hy0 : e y = 0 := by
        calc e y = e (1 * y) := by rw [one_mul]
          _ = e 1 * e y := hmul 1 y
          _ = 0 * e y := by rw [hzero]
          _ = 0 := zero_mul _
      rw [hy] at hy0
      exact one_ne_zero hy0
    · exact sub_eq_zero.mp hone
  have he0 : e 0 = 0 := by
    calc e 0 = e (1 - 1) := by rw [sub_self]
      _ = 1 - e 1 := hinv 1
      _ = 1 - 1 := by rw [he1]
      _ = 0 := sub_self 1
  have hsub : ∀ x y : F, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have hxy : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    calc e (x - y) = e (x * (1 - x⁻¹ * y)) := by rw [hxy]
      _ = e x * e (1 - x⁻¹ * y) := hmul _ _
      _ = e x * (1 - e (x⁻¹ * y)) := by rw [hinv]
      _ = e x * (1 - e x⁻¹ * e y) := by rw [hmul]
      _ = e x - (e x * e x⁻¹) * e y := by rw [mul_sub, mul_one, mul_assoc]
      _ = e x - e (x * x⁻¹) * e y := by rw [← hmul]
      _ = e x - e 1 * e y := by rw [mul_inv_cancel₀ hx]
      _ = e x - e y := by rw [he1, one_mul]
  have hneg : ∀ y : F, e (-y) = -e y := by
    intro y
    apply eq_neg_of_add_eq_zero_left
    by_contra hne
    obtain ⟨x, hx⟩ := e.surjective (e (-y) + e y)
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, he0] at hx
      exact hne hx.symm
    have heq : e (x - y) = e (-y) := by
      rw [hsub x y hx0, hx, add_sub_cancel_right]
    have hxy : x - y = -y := e.injective heq
    have hxzero : x = 0 := by
      have := congrArg (· + y) hxy
      simpa using this
    exact hx0 hxzero
  intro x y
  by_cases hx : x = 0
  · subst hx
    simp [he0]
  · calc e (x + y) = e (x - (-y)) := by rw [sub_neg_eq_add]
      _ = e x - e (-y) := hsub x (-y) hx
      _ = e x - (-e y) := by rw [hneg]
      _ = e x + e y := sub_neg_eq_add _ _
