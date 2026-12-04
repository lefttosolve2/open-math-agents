import OMAStatements.S_mo_236687

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ?_, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · constructor
    · intro h
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx, pow_eq_zero_iff two_ne_zero |>.mp hy⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · have : (g - 1) * z = 0 := by rw [sub_mul, h, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hz)
  · have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add y
    have := ((h1.pow 2).add (h2.pow 2)).div_const 2
    exact this.congr_deriv (by norm_num <;> ring)
