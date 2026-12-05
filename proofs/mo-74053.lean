import OMAStatements.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_74053.D
    positivity
  · intro x y
    unfold OMA.S_mo_74053.D
    rw [dist_comm (x 0) (y 0), dist_comm (x 1) (y 1),
      dist_comm (x 2) (y 2), dist_comm (x 3) (y 3)]
  · intro x y
    constructor
    · intro h
      unfold OMA.S_mo_74053.D at h
      funext i
      apply dist_eq_zero.mp
      fin_cases i <;>
        first
        | change dist (x 0) (y 0) = 0
        | change dist (x 1) (y 1) = 0
        | change dist (x 2) (y 2) = 0
        | change dist (x 3) (y 3) = 0
      all_goals
        linarith only [h, dist_nonneg (x := x 0) (y := y 0),
          dist_nonneg (x := x 1) (y := y 1), dist_nonneg (x := x 2) (y := y 2),
          dist_nonneg (x := x 3) (y := y 3)]
    · rintro rfl
      simp [OMA.S_mo_74053.D]
  · intro x y z
    unfold OMA.S_mo_74053.D
    linarith only [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
      dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]
