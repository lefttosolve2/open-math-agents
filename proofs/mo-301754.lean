import OMAStatements.S_mo_301754

open OMA.S_mo_301754

/-- Proof of the exact algebraic equivalence characterizing the solution of
`w + a * max 0 (g + w) = f` for any `a ≥ 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have h1ane : 1 + a ≠ 0 := ne_of_gt h1a
  constructor
  · intro hw
    split_ifs with hfg
    · rcases le_total 0 (g + w) with hgw | hgw
      · rw [max_eq_right hgw] at hw
        have hmul : (1 + a) * w = f - a * g := by linarith
        exact eq_div_of_mul_eq h1ane (by linarith)
      · rw [max_eq_left hgw] at hw
        have hw0 : w = f := by linarith
        have hg0 : g = -f := by linarith
        rw [hw0, hg0]
        field_simp
        ring
    · rcases le_total 0 (g + w) with hgw | hgw
      · rw [max_eq_right hgw] at hw
        have hpos : 0 ≤ (1 + a) * (g + w) := mul_nonneg (le_of_lt h1a) hgw
        exfalso
        apply hfg
        linarith
      · rw [max_eq_left hgw] at hw
        linarith
  · intro hw
    split_ifs at hw with hfg
    · have hgw : 0 ≤ g + w := by
        rw [hw]
        have heq : g + (f - a * g) / (1 + a) = (f + g) / (1 + a) := by
          field_simp
          ring
        rw [heq]
        exact div_nonneg hfg (le_of_lt h1a)
      rw [max_eq_right hgw, hw]
      field_simp
      ring
    · have hgw : g + w ≤ 0 := by
        rw [hw]
        linarith
      rw [max_eq_left hgw, hw]
      ring
