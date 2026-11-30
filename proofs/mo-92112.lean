import OMAStatements.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro x y s t hxy hst h
  subst t
  have hm : s * (x - y) = 0 := by linear_combination h
  have hs : s = 0 := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨hs, hs⟩