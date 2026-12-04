import OMAStatements.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have value : f 0 = 3 := by
    norm_num [f]
  have exponential (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * -(2 * x)) x := by
    simpa using ((hasDerivAt_id' x).fun_pow 2).fun_neg.exp
  have first : deriv f = fun x => -6 * x * Real.exp (-x ^ 2) := by
    funext x
    calc
      deriv f x = 3 * (Real.exp (-x ^ 2) * -(2 * x)) :=
        ((exponential x).const_mul 3).deriv
      _ = _ := by ring
  have second : deriv (deriv f) 0 = -6 := by
    rw [first]
    have linear := (hasDerivAt_id' (0 : ℝ)).const_mul (-6)
    have product : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
      simpa using linear.fun_mul (exponential 0)
    exact product.deriv
  refine ⟨value, ?_, ?_⟩
  · intro x
    have bound : Real.exp (-x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
    change 3 * Real.exp (-x ^ 2) ≤ 3
    linarith
  · rw [second, value, first]
    norm_num
