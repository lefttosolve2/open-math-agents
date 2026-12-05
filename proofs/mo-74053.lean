import OMAStatements.S_mo_74053

open OMA.S_mo_74053 in
theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold D
    positivity
  · unfold D
    simp only [dist_comm]
  · unfold D
    constructor
    · intro h
      have h0 := dist_nonneg (x := x 0) (y := y 0)
      have h1 := dist_nonneg (x := x 1) (y := y 1)
      have h2 := dist_nonneg (x := x 2) (y := y 2)
      have h3 := dist_nonneg (x := x 3) (y := y 3)
      have e0 : dist (x 0) (y 0) = 0 := by linarith
      have e1 : dist (x 1) (y 1) = 0 := by linarith
      have e2 : dist (x 2) (y 2) = 0 := by linarith
      have e3 : dist (x 3) (y 3) = 0 := by linarith
      funext i
      fin_cases i
      · exact dist_eq_zero.mp e0
      · exact dist_eq_zero.mp e1
      · exact dist_eq_zero.mp e2
      · exact dist_eq_zero.mp e3
    · rintro rfl
      simp
  · unfold D
    linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
      dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]
