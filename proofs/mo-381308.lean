import OMAStatements.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro m n hmn
  have hle : (m : ℝ) + Real.sqrt m + 1 ≤ (n : ℝ) + Real.sqrt n := by
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have h2 : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn.le)
    linarith
  have hlt : (⌊(m : ℝ) + Real.sqrt m⌋₊ : ℝ) + 1 ≤ (n : ℝ) + Real.sqrt n := by
    have hf : (⌊(m : ℝ) + Real.sqrt m⌋₊ : ℝ) ≤ (m : ℝ) + Real.sqrt m :=
      Nat.floor_le (by positivity)
    linarith
  exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hlt))
