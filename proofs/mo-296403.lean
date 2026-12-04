import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  refine ⟨fun c => ?_, ?_⟩
  · have htri : 1 ≤ |1-c| + |c| := by
      have := abs_add_le (1-c) c
      simp at this
      linarith
    rcases le_total p (1-p) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left htri hp0, mul_nonneg (sub_nonneg.mpr h) (abs_nonneg c)]
    · rw [min_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_left htri (by linarith : (0:ℝ) ≤ 1 - p),
        mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (1-c))]
  · rcases le_total p (1-p) with h | h
    · exact ⟨0, by rw [min_eq_left h]; simp⟩
    · exact ⟨1, by rw [min_eq_right h]; simp⟩
