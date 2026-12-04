import OMAStatements.S_mo_89044

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  intro u
  set c : ℝ := 1 / Real.sqrt 2 with hcdef
  have hd : ∀ x, HasDerivAt u ((0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2) x :=
    fun x => (hasDerivAt_const x c).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hderiv : deriv u = fun x => (0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2 :=
    funext fun x => (hd x).deriv
  have hd2 : HasDerivAt (fun x => (0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2)
      (-c) 0 := by
    have hn : HasDerivAt (fun x => 0 * Real.cosh x - c * Real.sinh x)
        (0 * Real.sinh 0 - c * Real.cosh 0) 0 :=
      ((Real.hasDerivAt_cosh 0).const_mul 0).sub ((Real.hasDerivAt_sinh 0).const_mul c)
    have hdn : HasDerivAt (fun x => Real.cosh x ^ 2) (↑2 * Real.cosh 0 ^ (2 - 1) * Real.sinh 0) 0 :=
      (Real.hasDerivAt_cosh 0).pow 2
    have := hn.div hdn (by positivity)
    exact this.congr_deriv (by simp)
  rw [hderiv, hd2.deriv]
  have hu0 : u 0 = c := by simp [u, hcdef]
  rw [hu0]
  have hcpos : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hcdef, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  intro h
  have : c ^ 3 = c * c ^ 2 := by ring
  rw [this, hc2] at h
  linarith
