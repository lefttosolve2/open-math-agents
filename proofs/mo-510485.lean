import OMAStatements.S_mo_510485

/-!
Counterexample proving that after fixing the integer parameters, the substitution
does not necessarily yield a quadratic equation with the same zero set over the
attainable integer values of z.

Setting a = 1, w = u = v = t = 0, p(z, a, u, v) = z^2 - 4z + 2, and q = 0 gives
lhs = z(z - 1)(z - 2), which vanishes at z = 0, 1, 2 but equals 6 at z = 3.
Any real quadratic vanishing at 0, 1, 2 must vanish identically, contradicting z = 3.
-/

open OMA.S_mo_510485

private lemma newVariable_one_zero (z : ℤ) : newVariable 1 0 z = (z : ℝ) := by
  simp [newVariable, coefficient]

private lemma counterexample_p_totalDegree :
    ((MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 * MvPolynomial.X 0 +
      MvPolynomial.C 2 : MvPolynomial (Fin 4) ℤ)).totalDegree ≤ 2 := by
  have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 2).totalDegree ≤ 2 := by
    calc ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 2).totalDegree
        ≤ 2 * (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ = 2 := by rw [MvPolynomial.totalDegree_X]
  have h2 : (MvPolynomial.C 4 * (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)).totalDegree ≤ 1 := by
    calc (MvPolynomial.C 4 * (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)).totalDegree
        ≤ (MvPolynomial.C (4 : ℤ) : MvPolynomial (Fin 4) ℤ).totalDegree +
            (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have h3 : ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 2 -
      MvPolynomial.C 4 * MvPolynomial.X 0).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    omega
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  rw [MvPolynomial.totalDegree_C]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_510485.main := by
  intro h
  let p : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 * MvPolynomial.X 0 + MvPolynomial.C 2
  have hnv : newVariable 1 0 1 ≠ 0 := by
    simp [newVariable_one_zero]
  obtain ⟨A, B, C, hABC⟩ :=
    h 1 0 0 0 0 ⟨0, rfl⟩ hnv p 0 counterexample_p_totalDegree (by simp)
  have hlhs : ∀ z : ℤ, lhs 1 0 0 0 0 p 0 z =
      (z : ℝ) ^ 2 + ((z : ℝ) ^ 2 - 4 * (z : ℝ) + 2) * (z : ℝ) := by
    intro z
    simp [lhs, p, coefficient, newVariable_one_zero]
  have h0 : A * (0 : ℝ) ^ 2 + B * (0 : ℝ) + C = 0 := by
    have := (hABC 0).mp (by rw [hlhs 0]; norm_num)
    simpa [newVariable_one_zero] using this
  have h1 : A * (1 : ℝ) ^ 2 + B * (1 : ℝ) + C = 0 := by
    have := (hABC 1).mp (by rw [hlhs 1]; norm_num)
    simpa [newVariable_one_zero] using this
  have h2 : A * (2 : ℝ) ^ 2 + B * (2 : ℝ) + C = 0 := by
    have := (hABC 2).mp (by rw [hlhs 2]; norm_num)
    simpa [newVariable_one_zero] using this
  have h3 : lhs 1 0 0 0 0 p 0 3 = 0 := by
    refine (hABC 3).mpr ?_
    rw [newVariable_one_zero]
    push_cast
    linarith
  rw [hlhs 3] at h3
  norm_num at h3
