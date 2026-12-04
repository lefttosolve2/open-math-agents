import OMAStatements.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hA : (0:ℤ) < 2 ^ r := by positivity
  generalize (2:ℤ) ^ r = A at hA hm ⊢
  rcases lt_trichotomy A t with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hm; rw [min_eq_left h.le]
    rw [abs_of_neg (by linarith)]
    nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨show (0:ℤ) ≤ m + A by linarith, show m - t + 1 ≤ 0 by linarith⟩)]
  · subst h
    simp at hm
    linarith [hm.1, hm.2]
  · rw [min_eq_right h.le, max_eq_left h.le] at hm; rw [min_eq_right h.le]
    rw [abs_of_pos (by linarith)]
    nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨show (0:ℤ) ≤ m + t by linarith, show m - A + 1 ≤ 0 by linarith⟩)]
