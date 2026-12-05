import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : (0 : ℝ) < 1 + a := by linarith
  constructor
  · intro heq
    by_cases hgw : 0 ≤ g + w
    · rw [max_eq_right hgw] at heq
      have hfg : 0 ≤ f + g := by nlinarith
      rw [if_pos hfg, eq_div_iff h1a.ne']
      linarith
    · push Not at hgw
      rw [max_eq_left hgw.le, mul_zero, add_zero] at heq
      have hfg : ¬ 0 ≤ f + g := by linarith
      rw [if_neg hfg]
      exact heq
  · intro hw
    by_cases hfg : 0 ≤ f + g
    · rw [if_pos hfg] at hw
      rw [hw]
      have hgw : 0 ≤ g + (f - a * g) / (1 + a) := by
        have : g + (f - a * g) / (1 + a) = (f + g) / (1 + a) := by
          field_simp [h1a.ne']; ring
        rw [this]
        exact div_nonneg hfg h1a.le
      rw [max_eq_right hgw]
      field_simp [h1a.ne']
      ring
    · rw [if_neg hfg] at hw
      rw [hw]
      have hgw : g + f ≤ 0 := by linarith
      rw [max_eq_left hgw, mul_zero, add_zero]
