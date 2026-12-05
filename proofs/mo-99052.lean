import OMAStatements.S_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, hsum, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination hsum
    rw [hz]
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by norm_num)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by norm_num)
    have hsq : (Z - X - Y)^2 = (2 * x * y)^2 := calc
      (Z - X - Y)^2 = (X + Y - Z)^2 := by ring
      _ = 4 * X * Y := h
      _ = (2 * x * y)^2 := by rw [← hx, ← hy]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
    · refine ⟨x, y, -(x + y), by ring, hx, hy, ?_⟩
      calc
        (-(x + y))^2 = x^2 + y^2 + 2 * x * y := by ring
        _ = Z := by rw [hx, hy, ← hplus]; ring
    · refine ⟨x, -y, -(x + -y), by ring, hx, ?_, ?_⟩
      · calc
          (-y)^2 = y^2 := by ring
          _ = Y := hy
      · calc
          (-(x + -y))^2 = x^2 + y^2 + -(2 * x * y) := by ring
          _ = Z := by rw [hx, hy, ← hminus]; ring
