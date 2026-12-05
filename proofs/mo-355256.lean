import OMAStatements.S_mo_355256

namespace OMA.P_mo_355256

theorem solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  dsimp only
  let k := Real.pi / L
  let u : ℝ → ℝ := fun x => Real.sin (k * x)
  let v : ℝ → ℝ := fun x => Real.cos (k * x)
  have hu' : ∀ x : ℝ, HasDerivAt u (k * v x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := (Real.hasDerivAt_sin (k * x)).comp x h1
    rwa [show Real.cos (k * x) * k = k * v x by dsimp only [v]; ring] at h2
  have hv' : ∀ x : ℝ, HasDerivAt v (-k * u x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := (Real.hasDerivAt_cos (k * x)).comp x h1
    rwa [show -Real.sin (k * x) * k = -k * u x by dsimp only [u]; ring] at h2
  have hdu : deriv u = fun x => k * v x := funext fun x => (hu' x).deriv
  have hdv : deriv v = fun x => -k * u x := funext fun x => (hv' x).deriv
  have hkL : k * L = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
  have hkL2 : k * (L / 2) = Real.pi / 2 := by
    rw [← mul_div_assoc, hkL]
  refine ⟨by simp [u], ?_, ?_, by rw [hdv]; simp [u], ?_, by simp [v], ?_, ?_⟩
  · show Real.sin (k * L) = 0
    rw [hkL, Real.sin_pi]
  · show Real.sin (k * (L / 2)) = 1
    rw [hkL2, Real.sin_pi_div_two]
  · rw [hdv]
    show -k * Real.sin (k * L) = 0
    rw [hkL, Real.sin_pi, mul_zero]
  · intro x
    rw [hdu]
    have h2 : HasDerivAt (fun y => k * v y) (k * (-k * u x)) x := (hv' x).const_mul k
    rw [h2.deriv]
    ring
  · intro x
    rw [hdv]
    have h2 : HasDerivAt (fun y => -k * u y) (-k * (k * v x)) x := (hu' x).const_mul (-k)
    rw [h2.deriv]
    ring

end OMA.P_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main :=
  OMA.P_mo_355256.solution
