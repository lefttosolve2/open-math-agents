import OMAStatements.S_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hk : k * L = Real.pi := by simp only [k]; field_simp
  have du : ∀ x, HasDerivAt u (Real.cos (k * x) * k) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul k).sin
  have dv : ∀ x, HasDerivAt v (-Real.sin (k * x) * k) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul k).cos
  have hdu : deriv u = fun x => Real.cos (k * x) * k := funext fun x => (du x).deriv
  have hdv : deriv v = fun x => -Real.sin (k * x) * k := funext fun x => (dv x).deriv
  have ddu : ∀ x, HasDerivAt (fun x => Real.cos (k * x) * k) (-Real.sin (k * x) * k * k) x :=
    fun x => (dv x).mul_const k
  have ddv : ∀ x, HasDerivAt (fun x => -Real.sin (k * x) * k) (-(Real.cos (k * x) * k) * k) x :=
    fun x => (du x).neg.mul_const k
  refine ⟨by simp [u], ?_, ?_, ?_, ?_, by simp [v], fun x => ?_, fun x => ?_⟩
  · simp only [u, hk, Real.sin_pi]
  · simp only [u]
    rw [show k * (L / 2) = Real.pi / 2 by rw [← hk]; ring, Real.sin_pi_div_two]
  · rw [hdv]; simp
  · rw [hdv]; simp [hk]
  · rw [hdu, (ddu x).deriv]; simp only [u]; ring
  · rw [hdv, (ddv x).deriv]; simp only [v]; ring
