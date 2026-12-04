import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : 0 < 1 + a := by linarith
  have h1a' := h1a.ne'
  constructor
  · intro h
    split_ifs with hfg
    · rcases le_total 0 (g+w) with hgw | hgw
      · rw [max_eq_right hgw] at h
        rw [eq_div_iff h1a']
        linarith
      · rw [max_eq_left hgw] at h
        have hw : w = f := by linarith
        have hg : g = -f := by linarith
        rw [eq_div_iff h1a', hw, hg]
        ring
    · rcases le_total 0 (g+w) with hgw | hgw
      · rw [max_eq_right hgw] at h
        exfalso
        nlinarith [mul_nonneg ha hgw]
      · rw [max_eq_left hgw] at h
        linarith
  · intro h
    split_ifs at h with hfg
    · have h1 : 0 ≤ g + w := by
        rw [h, show g + (f - a*g)/(1+a) = (f+g)/(1+a) by field_simp; ring]
        exact div_nonneg hfg h1a.le
      rw [max_eq_right h1, h]
      field_simp
      ring
    · have h1 : g + w ≤ 0 := by rw [h]; linarith
      rw [max_eq_left h1, h]
      ring
