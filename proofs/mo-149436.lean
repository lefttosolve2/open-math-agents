import OMAStatements.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  let f : ℝ → ℝ := fun x => 3 * Real.exp (-x ^ 2)
  change f 0 = 3 ∧ (∀ x, f x ≤ 3) ∧
    deriv (deriv f) 0 + deriv f 0 - f 0 * (f 0 - 2) * (f 0 - 1) = -12
  have hf0 : f 0 = 3 := by norm_num [f]
  refine ⟨hf0, fun x => ?_, ?_⟩
  · have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
    dsimp [f]
    linarith
  · have he (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2))
        (Real.exp (-x ^ 2) * (-((2 : ℝ) * x))) x := by
      simpa using (hasDerivAt_pow 2 x).neg.exp
    have hf' : deriv f = fun x => (-6 * x) * Real.exp (-x ^ 2) := by
      funext x
      rw [((he x).const_mul 3).deriv]
      ring
    have h0 : deriv (fun x : ℝ => (-6 * x) * Real.exp (-x ^ 2)) 0 = -6 := by
      have hh : HasDerivAt (fun x : ℝ => (-6 * x) * Real.exp (-x ^ 2)) _ 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (-6)).mul (he 0)
      rw [hh.deriv]
      norm_num
    rw [hf0, hf', h0]
    norm_num
