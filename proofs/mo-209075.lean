import OMAStatements.S_mo_209075

-- Proof against a statement another account has sent (pull request 157485); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209075.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h1 := ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add ((hasDerivAt_neg t).exp)
    have h2 := h1.div_const 2
    exact h2.congr_deriv (by simp only [m]; ring)
  · simp [m]
  · intro t
    simp only [q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp only [q, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
    norm_num
  · have h : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by
      funext t; simp only [m, q]; ring
    rw [h]
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).div_const 2
    simpa using this
