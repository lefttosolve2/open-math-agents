import OMAStatements.S_mo_371999

-- Proof against a statement another account has sent (pull request 159294); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371999.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have hd : ∀ t, HasDerivAt (fun t : ℝ => a * Real.cos t + b * Real.sin t) (-a * Real.sin t + b * Real.cos t) t := by
    intro t
    have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    exact this.congr_deriv (by ring)
  have hd' : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) = fun t => -a * Real.sin t + b * Real.cos t := by
    funext t; exact (hd t).deriv
  have hd2 : ∀ t, HasDerivAt (fun t : ℝ => -a * Real.sin t + b * Real.cos t) (-a * Real.cos t - b * Real.sin t) t := by
    intro t
    have := ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
    exact this.congr_deriv (by ring)
  refine ⟨?_, by simp, ?_⟩
  · intro t
    rw [hd', (hd2 t).deriv]; ring
  · rw [hd']; simp
