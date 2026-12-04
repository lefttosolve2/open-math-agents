import OMAStatements.S_mo_388570

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb hsum
  calc
    max a b ≤ a + b := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
    _ ≤ c + d := hsum
    _ ≤ 2 * max c d := by
      rw [two_mul]
      exact add_le_add (le_max_left c d) (le_max_right c d)
