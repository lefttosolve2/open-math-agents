import OMAStatements.S_mo_355256

-- Problem: mo-355256
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hL' := hL.ne'
  have hk : k * L = Real.pi := by show Real.pi / L * L = Real.pi; field_simp
  have hk2 : k * (L/2) = Real.pi/2 := by show Real.pi / L * (L/2) = Real.pi/2; field_simp
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => k * x) k x := fun x => ((hasDerivAt_id x).const_mul k).congr_deriv (by simp)
  have hs : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * x) * k) x := fun x => (Real.hasDerivAt_sin (k*x)).comp x (hl x)
  have hc : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * x) * k) x := fun x => (Real.hasDerivAt_cos (k*x)).comp x (hl x)
  have du : deriv u = fun x => k * Real.cos (k * x) := funext fun x => (hs x).deriv.trans (mul_comm _ _)
  have dv : deriv v = fun x => (-k) * Real.sin (k * x) := funext fun x => (hc x).deriv.trans (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · show Real.sin (k * 0) = 0; simp
  · show Real.sin (k * L) = 0; rw [hk]; exact Real.sin_pi
  · show Real.sin (k * (L/2)) = 1; rw [hk2]; exact Real.sin_pi_div_two
  · rw [dv]; simp
  · rw [dv]; show (-k) * Real.sin (k * L) = 0; rw [hk]; simp
  · show Real.cos (k * 0) = 1; simp
  · rw [du]
    show deriv (fun x => k * Real.cos (k * x)) x = -(k^2) * Real.sin (k * x)
    rw [((hc x).const_mul k).deriv]; ring
  · rw [dv]
    show deriv (fun x => (-k) * Real.sin (k * x)) x = -(k^2) * Real.cos (k * x)
    rw [((hs x).const_mul (-k)).deriv]; ring
