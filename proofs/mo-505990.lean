import OMAStatements.S_mo_505990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  have hf_diff : ContDiff ℝ ⊤ (fun x : ℝ => 2 + Real.cos x) :=
    contDiff_const.add Real.contDiff_cos
  have hf_per : Function.Periodic (fun x : ℝ => 2 + Real.cos x) (2 * Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  have hf_pos : ∀ x : ℝ, 0 < 2 + Real.cos x := by
    intro x
    have := Real.neg_one_le_cos x
    linarith
  have h0 := h (fun x => 2 + Real.cos x) hf_diff hf_per hf_pos 0
  have hderiv : deriv (fun x : ℝ => 2 + Real.cos x) = fun x => -Real.sin x := by
    ext x
    have : HasDerivAt (fun x : ℝ => 2 + Real.cos x) (0 + (-Real.sin x)) x :=
      (hasDerivAt_const x 2).add (Real.hasDerivAt_cos x)
    simpa using this.deriv
  have hderiv2 : deriv (fun x : ℝ => -Real.sin x) = fun x => -Real.cos x := by
    ext x
    have : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos x) x :=
      (Real.hasDerivAt_sin x).neg
    exact this.deriv
  have htheta : (fun t : ℝ => (2 + Real.cos t) * OMA.S_mo_505990.thetaX (fun x => 2 + Real.cos x) t) =
      fun t => -Real.sin t := by
    ext t
    simp only [OMA.S_mo_505990.thetaX, hderiv]
    have ht : 2 + Real.cos t ≠ 0 := (hf_pos t).ne'
    field_simp
  simp only [OMA.S_mo_505990.ddCtop, OMA.S_mo_505990.thetaX, OMA.S_mo_505990.codiffLee,
    htheta, hderiv, hderiv2] at h0
  norm_num at h0
