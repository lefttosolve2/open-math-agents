import OMAStatements.S_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : a + 1 ≤ b := by omega
      have hgap_real : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hgap
      have hsign : (a : ℝ) - (b : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hsign]
      linarith
    · have hgap : b + 1 ≤ a := by omega
      have hgap_real : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgap
      have hsign : 0 ≤ (a : ℝ) - (b : ℝ) := by linarith
      rw [abs_of_nonneg hsign]
      linarith
  · intro a
    simp [Int.cast_add]
