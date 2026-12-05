import OMAStatements.S_mo_89044

/-!
# ODE discrepancy for u(x) = (1 / sqrt 2) / cosh(x) at x = 0 (Proof)

We prove `OMA.S_mo_89044.main`. Setting `c = 1 / Real.sqrt 2`, we have `u 0 = c` and
`u'' 0 = -c`, whereas `-c + c^3 = -c / 2 != c` since `c > 0` and `c^2 = 1 / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  dsimp only
  let c : ℝ := 1 / Real.sqrt 2
  let u : ℝ → ℝ := fun x => c / Real.cosh x
  have hc_pos : 0 < c := by positivity
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [div_pow, one_pow, hsqrt]
  have hdu : ∀ x : ℝ, HasDerivAt u (-c * Real.sinh x / (Real.cosh x * Real.cosh x)) x := by
    intro x
    have hinv : HasDerivAt (fun t : ℝ => (Real.cosh t)⁻¹)
        (-(Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
    have hmul := hinv.const_mul c
    have heq : (fun t : ℝ => c * (Real.cosh t)⁻¹) = u := by
      funext t
      simp [u, div_eq_mul_inv]
    rw [heq] at hmul
    have hval : c * (-(Real.sinh x) / Real.cosh x ^ 2) =
        -c * Real.sinh x / (Real.cosh x * Real.cosh x) := by
      rw [sq]
      ring
    rwa [hval] at hmul
  have hderiv_u : deriv u = fun x => -c * Real.sinh x / (Real.cosh x * Real.cosh x) := by
    funext x
    exact (hdu x).deriv
  have hd2 : HasDerivAt (deriv u) (-c) 0 := by
    rw [hderiv_u]
    have hnum : HasDerivAt (fun x : ℝ => -c * Real.sinh x) (-c * Real.cosh 0) 0 :=
      (Real.hasDerivAt_sinh 0).const_mul (-c)
    have hden : HasDerivAt (fun x : ℝ => Real.cosh x * Real.cosh x)
        (Real.sinh 0 * Real.cosh 0 + Real.cosh 0 * Real.sinh 0) 0 :=
      (Real.hasDerivAt_cosh 0).mul (Real.hasDerivAt_cosh 0)
    have hdiv := hnum.div hden (mul_ne_zero (Real.cosh_pos 0).ne' (Real.cosh_pos 0).ne')
    have hval : (-c * Real.cosh 0 * (Real.cosh 0 * Real.cosh 0) -
        (-c * Real.sinh 0) * (Real.sinh 0 * Real.cosh 0 + Real.cosh 0 * Real.sinh 0)) /
        (Real.cosh 0 * Real.cosh 0) ^ 2 = -c := by
      simp [Real.cosh_zero, Real.sinh_zero]
    rwa [hval] at hdiv
  have hu0 : u 0 = c := by simp [u, Real.cosh_zero]
  have hd2_eq : deriv (deriv u) 0 = -c := hd2.deriv
  change deriv (deriv u) 0 + u 0 ^ 3 ≠ u 0
  rw [hd2_eq, hu0]
  have hc3 : c ^ 3 = c / 2 := by
    calc
      c ^ 3 = c * c ^ 2 := by ring
      _ = c * (1 / 2) := by rw [hc2]
      _ = c / 2 := by ring
  linarith
