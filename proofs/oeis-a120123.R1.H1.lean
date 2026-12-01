import OMAReductions.R_oeis_a120123_R1

-- Step oeis-a120123.R1.H1: hypothesis H1 of reduction oeis-a120123.R1
-- Credit: @Heroic297
-- H1 := 139968 ∈ {m : ℕ | 0 < m ∧ IsDigitProductTotientSumFixedPoint m}
-- digits(139968) = [8,6,9,9,3,1]; prod = 11664; sum = 36; φ(36) = 12; 11664 * 12 = 139968.

theorem OMA.solution : OMA.R_oeis_a120123_R1.H1 := by
  simp only [OMA.R_oeis_a120123_R1.H1, Set.mem_setOf_eq,
    OMA.S_oeis_a120123.IsDigitProductTotientSumFixedPoint]
  exact ⟨by norm_num, by decide⟩
