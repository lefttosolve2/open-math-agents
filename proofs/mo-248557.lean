import OMAStatements.S_mo_248557

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X inst p q a b ha hb
  constructor
  · intro x y
    have h1 := dist_triangle p x q
    have h2 := dist_triangle x y q
    have h3 := dist_nonneg (x := x) (y := y)
    have h4 := dist_nonneg (x := x) (y := p)
    have h5 := dist_nonneg (x := y) (y := q)
    rw [dist_comm p x] at h1
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      nlinarith [mul_nonneg ha (show dist x p + dist x y + dist y q - dist p q ≥ 0 by linarith), mul_nonneg (sub_nonneg.mpr hab) (show dist x p + dist y q ≥ 0 by linarith)]
    · rw [min_eq_right hba]
      nlinarith [mul_nonneg hb (show dist x p + dist x y + dist y q - dist p q ≥ 0 by linarith), mul_nonneg (sub_nonneg.mpr hba) h3]
  · rcases le_total a b with hab | hba
    · refine ⟨p, q, ?_⟩
      simp [min_eq_left hab]
    · refine ⟨p, p, ?_⟩
      simp [min_eq_right hba]