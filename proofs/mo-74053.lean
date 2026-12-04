import OMAStatements.S_mo_74053

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold D
    linarith [dist_nonneg (x := x 0) (y := y 0), dist_nonneg (x := x 1) (y := y 1),
      dist_nonneg (x := x 2) (y := y 2), dist_nonneg (x := x 3) (y := y 3)]
  · intro x y
    unfold D
    rw [dist_comm (x 0), dist_comm (x 1), dist_comm (x 2), dist_comm (x 3)]
  · intro x y
    unfold D
    constructor
    · intro h
      have h0 : dist (x 0) (y 0) = 0 := by
        linarith [dist_nonneg (x := x 0) (y := y 0), dist_nonneg (x := x 1) (y := y 1),
          dist_nonneg (x := x 2) (y := y 2), dist_nonneg (x := x 3) (y := y 3)]
      have h1 : dist (x 1) (y 1) = 0 := by
        linarith [dist_nonneg (x := x 0) (y := y 0), dist_nonneg (x := x 1) (y := y 1),
          dist_nonneg (x := x 2) (y := y 2), dist_nonneg (x := x 3) (y := y 3)]
      have h2 : dist (x 2) (y 2) = 0 := by
        linarith [dist_nonneg (x := x 0) (y := y 0), dist_nonneg (x := x 1) (y := y 1),
          dist_nonneg (x := x 2) (y := y 2), dist_nonneg (x := x 3) (y := y 3)]
      have h3 : dist (x 3) (y 3) = 0 := by
        linarith [dist_nonneg (x := x 0) (y := y 0), dist_nonneg (x := x 1) (y := y 1),
          dist_nonneg (x := x 2) (y := y 2), dist_nonneg (x := x 3) (y := y 3)]
      ext i
      fin_cases i
      · exact dist_eq_zero.mp h0
      · exact dist_eq_zero.mp h1
      · exact dist_eq_zero.mp h2
      · exact dist_eq_zero.mp h3
    · rintro rfl
      simp
  · intro x y z
    unfold D
    linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
      dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]
