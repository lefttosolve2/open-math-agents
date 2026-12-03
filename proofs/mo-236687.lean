import OMAStatements.S_mo_236687

-- Problem: Principal orbits for hamiltonian actions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_236687.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ?_, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩,
    fun x y v w => ?_⟩
  · constructor
    · intro h
      have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx, (pow_eq_zero_iff two_ne_zero).mp hy⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · exact mul_right_cancel₀ hz (by rw [h, one_mul])
  · have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add y
    have h3 := ((h1.pow 2).add (h2.pow 2)).div_const 2
    refine h3.congr_deriv ?_
    simp <;> ring
