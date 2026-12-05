import OMAStatements.S_mo_429693

-- Problem: On ellipticity and Fredholmness on smooth sections
-- Upstream: formal-conjectures statements/mo-429693.lean:0 (declaration OMA.S_mo_429693.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open OMA.S_mo_429693 in
theorem OMA.solution : type_of% @OMA.S_mo_429693.main := by
  refine ⟨!![0,1;0,0], ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this
  · simp [Matrix.det_fin_two]
  · let N : V →L[ℝ] V := ContinuousLinearMap.pi fun i =>
      (∑ j, (!![0,1;0,0] : Mat) i j • (D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) j)) : V →L[ℝ] S)
    refine ⟨ContinuousLinearEquiv.equivOfInverse (1 + N) (1 - N) ?_ ?_, ?_⟩
    · intro f
      funext i
      fin_cases i <;> simp [N, Fin.sum_univ_two]
    · intro f
      funext i
      fin_cases i <;> simp [N, Fin.sum_univ_two]
    · intro f
      funext i
      simp [N, act]
