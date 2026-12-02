import OMAStatements.S_mo_335960

-- Problem: mo-335960: a finite identity for the continued fraction for e.
-- Upstream: statements/mo-335960.lean (declaration OMA.S_mo_335960.main)
-- Credit: @DataCraftsmanAU (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by positivity
    have hd : ((0 + 1 : ℕ) : ℝ) * x + 1 - ((0 + 1 : ℕ) : ℝ) = x := by push_cast; ring
    rw [hd]
    norm_num [OMA.S_mo_335960.fraction, OMA.S_mo_335960.partialSum, Finset.sum_range_succ,
      Nat.factorial]
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxi : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    have hy : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by
      have : ((n : ℝ) + 2) / x = ((n : ℝ) + 2) * (1 / x) := by ring
      rw [this]; nlinarith
    have hd : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by nlinarith
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hfac : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    have hden : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - ((n + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) / x := by
      push_cast; field_simp; ring
    have hnum : (n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1
        = (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / x := by
      field_simp; ring
    have hden2 : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by
      push_cast; ring
    have hs : OMA.S_mo_335960.partialSum (n + 1 + 1) = OMA.S_mo_335960.partialSum (n + 1)
        + 1 / ((n + 1 + 1).factorial : ℝ) := by
      simp only [OMA.S_mo_335960.partialSum]
      rw [Finset.sum_range_succ _ (n + 1 + 1)]
    rw [show OMA.S_mo_335960.fraction (n + 1) x = OMA.S_mo_335960.fraction n
      ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) from rfl, ih _ hy, hden, hnum, hden2, hs, hfac]
    generalize hD : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) = D at hd ⊢
    have hN : ((n : ℝ) + 3) * x - ((n : ℝ) + 2) = D + (x - 1) := by rw [← hD]; ring
    rw [hN]
    field_simp
    try ring
