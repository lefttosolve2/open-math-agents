import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hp1
  constructor
  · intro c
    rcases le_total p (1-p) with h | h
    · rw [min_eq_left h]
      rcases le_total c 0 with hc | hc
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1-c), abs_of_nonpos hc]
        nlinarith [mul_nonneg (show 0 ≤ -c by linarith) (show 0 ≤ 1-2*p by linarith)]
      · rcases le_total c 1 with hc1 | hc1
        · rw [abs_of_nonneg (by linarith : 0 ≤ 1-c), abs_of_nonneg hc]
          nlinarith [mul_nonneg hc (show 0 ≤ 1-2*p by linarith)]
        · rw [abs_of_nonpos (by linarith : 1-c ≤ 0), abs_of_nonneg hc]
          nlinarith [mul_nonneg (show 0 ≤ c-1 by linarith) hp]
    · rw [min_eq_right h]
      rcases le_total c 0 with hc | hc
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1-c), abs_of_nonpos hc]
        nlinarith [mul_nonneg (show 0 ≤ -c by linarith) (show 0 ≤ 1-p by linarith)]
      · rcases le_total c 1 with hc1 | hc1
        · rw [abs_of_nonneg (by linarith : 0 ≤ 1-c), abs_of_nonneg hc]
          nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (show 0 ≤ 2*p-1 by linarith)]
        · rw [abs_of_nonpos (by linarith : 1-c ≤ 0), abs_of_nonneg hc]
          nlinarith [mul_nonneg (show 0 ≤ c-1 by linarith) hp]
  · rcases le_total p (1-p) with h | h
    · refine ⟨0, ?_⟩
      simp [min_eq_left h]
    · refine ⟨1, ?_⟩
      simp [min_eq_right h]