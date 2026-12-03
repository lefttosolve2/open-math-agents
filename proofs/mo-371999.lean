import OMAStatements.S_mo_371999

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => a * Real.cos t + b * Real.sin t)
      (-a * Real.sin t + b * Real.cos t) t := by
    intro t
    have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    exact this.congr_deriv (by ring)
  have h1' : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t => -a * Real.sin t + b * Real.cos t := funext fun t => (h1 t).deriv
  have h2 : ∀ t, HasDerivAt (fun t : ℝ => -a * Real.sin t + b * Real.cos t)
      (-a * Real.cos t - b * Real.sin t) t := by
    intro t
    have := ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
    exact this.congr_deriv (by ring)
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [h1', (h2 t).deriv]; ring
  · rw [h1']; simp
