import OMAStatements.S_arxiv_2109_07985

open OMA.S_arxiv_2109_07985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hq : q ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero]; exact h)
    exact MvPolynomial.X_ne_zero 0 h1
  have ht : t ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero]; exact h)
    exact MvPolynomial.X_ne_zero 1 h1
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero, map_sub, map_pow, map_one]; exact h)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (2 : ℚ))) h1
    norm_num at h2
  have h4 : t ^ 4 + q ^ 6 ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero, map_add, map_pow, map_pow]; exact h)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
    norm_num at h2
  have hC : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanC2, deformedCartan, qInt, zpow_neg] <;> field_simp <;> ring
  have hdet : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [hC, Matrix.det_fin_two_of]
    simp only [zpow_neg]
    field_simp
    ring
  refine ⟨hC, hdet, ?_, ?_⟩
  · rw [hdet]
    simp only [zpow_neg]
    field_simp
    ring
  · apply Matrix.inv_eq_right_inv
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;> field_simp <;> ring
