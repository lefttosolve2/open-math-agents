import OMAStatements.S_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x+y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    subst hx hy
    have h' : (x^2+y^2-Z - 2*x*y) * (x^2+y^2-Z + 2*x*y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact ⟨x, -y, -(x + -y), by ring, rfl, by ring, by linear_combination h1⟩
    · exact ⟨x, y, -(x+y), by ring, rfl, rfl, by linear_combination h1⟩
