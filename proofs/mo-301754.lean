import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hden : 0 < 1 + a := by linarith
  constructor
  · intro h
    by_cases hgw : 0 ≤ g+w
    · rw [max_eq_right hgw] at h
      have hfg : 0 ≤ f+g := by
        linarith [mul_nonneg ha hgw]
      rw [if_pos hfg, eq_div_iff hden.ne']
      linarith
    · have hh : w = f := by simpa [max_eq_left (le_of_not_ge hgw)] using h
      subst w
      rw [if_neg (by simpa [add_comm] using hgw)]
  · intro h
    by_cases hfg : 0 ≤ f+g
    · rw [if_pos hfg] at h
      rw [eq_div_iff hden.ne'] at h
      have hg' : 0 ≤ g+w := by
        apply nonneg_of_mul_nonneg_left _ hden
        nlinarith
      rw [max_eq_right hg']
      linarith
    · rw [if_neg hfg] at h
      subst w
      rw [max_eq_left (by linarith [lt_of_not_ge hfg]), mul_zero, add_zero]
