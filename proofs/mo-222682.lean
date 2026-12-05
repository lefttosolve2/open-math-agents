import OMAStatements.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases had : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination had
    subst hd
    have h22 : (2:ℂ) = 0 := by linear_combination -h1 - h5
    norm_num at h22
  · have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right had
    have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right had
    subst hb hc
    simp only [mul_zero, add_zero, sub_zero] at h1 h4 h5
    have ha : a = 1 ∨ a = -1 := by
      have h0 : (a - 1) * (a + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h0 with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    rcases ha with rfl | rfl
    · left
      exact ⟨rfl, rfl, rfl, by linear_combination h5⟩
    · right
      exact ⟨rfl, rfl, rfl, by linear_combination -h5⟩
