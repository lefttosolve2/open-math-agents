import OMAStatements.S_mo_130638

open OMA.S_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ
  have hagm_pos : ∀ n : ℕ, 0 < (agm β n).1 ∧ 0 < (agm β n).2 := by
    intro n
    induction n with
    | zero => simp [agm]; linarith
    | succ n ih =>
      simp only [agm]
      exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩
  have hinv : ∀ n : ℕ,
      (magm β n).1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).1 ^ 2 ∧
      (magm β n).2.1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).2 ^ 2 := by
    intro n
    induction n with
    | zero =>
      simp [magm, agm]
    | succ n ih =>
      obtain ⟨hxpos, hypos⟩ := hagm_pos n
      obtain ⟨h1, h2⟩ := ih
      have hsqrt : Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)) =
          (2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2) := by
        rw [h1, h2]
        have heq : (2 : ℝ) ^ n * (agm β n).1 ^ 2 * ((2 : ℝ) ^ n * (agm β n).2 ^ 2) =
            ((2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2)) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      simp only [magm, agm]
      rw [hsqrt]
      constructor
      · have hsum : ((magm β n).1 + (magm β n).2.1) / 2 - ((magm β n).2.2 - (2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2)) =
            (((magm β n).1 - (magm β n).2.2) + ((magm β n).2.1 - (magm β n).2.2)) / 2 +
              (2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2) := by ring
        rw [hsum, h1, h2]
        ring
      · rw [Real.sq_sqrt (mul_pos hxpos hypos).le]
        ring
  intro n
  induction n with
  | zero =>
    simp [magm]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨h1, h2⟩ := hinv n
    have hstep : (magm β (n + 1)).1 =
        (magm β n).1 - ((magm β n).1 - (magm β n).2.1) / 2 := by
      simp only [magm]
      ring
    have hdiff : (magm β n).1 - (magm β n).2.1 =
        (2 : ℝ) ^ n * ((agm β n).1 ^ 2 - (agm β n).2 ^ 2) := by
      linarith
    rw [hstep, hdiff, ih]
    ring
