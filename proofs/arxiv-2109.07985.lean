import OMAStatements.S_arxiv_2109_07985

open OMA.S_arxiv_2109_07985

private lemma algebraMap_mv_ne_zero (p : MvPolynomial (Fin 2) ℚ)
    (hp : MvPolynomial.eval ![2, 1] p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K p ≠ 0 := by
  intro h
  have hp0 : p = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K (by simpa using h)
  exact hp (by simp [hp0])

private lemma zpm4 (x : K) : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by
  rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have hq0 : q ≠ 0 :=
    algebraMap_mv_ne_zero (MvPolynomial.X 0) (by simp)
  have ht0 : t ≠ 0 :=
    algebraMap_mv_ne_zero (MvPolynomial.X 1) (by simp)
  have hq2m1 : q ^ 2 - 1 ≠ 0 := by
    have hmv := algebraMap_mv_ne_zero (MvPolynomial.X 0 ^ 2 - 1) (by norm_num)
    simpa [q] using hmv
  have hqsub : q - q⁻¹ ≠ 0 := by
    have heq : q - q⁻¹ = (q ^ 2 - 1) / q := by
      field_simp
    rw [heq]
    exact div_ne_zero hq2m1 hq0
  have hpoly : t ^ 4 + q ^ 6 ≠ 0 := by
    have hmv := algebraMap_mv_ne_zero (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6) (by norm_num)
    simpa [t, q] using hmv
  have hpoly' : q ^ 6 + t ^ 4 ≠ 0 := by rwa [add_comm] at hpoly
  have hdenom0 : 1 + q ^ 6 * t ^ (-4 : ℤ) ≠ 0 := by
    have heq : 1 + q ^ 6 * t ^ (-4 : ℤ) = (t ^ 4 + q ^ 6) / t ^ 4 := by
      rw [zpm4]
      field_simp
    rw [heq]
    exact div_ne_zero hpoly (pow_ne_zero 4 ht0)
  have hcartan : cartanC2 =
      !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanC2, deformedCartan, qInt] <;>
      field_simp <;> ring
  have hdet1 : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [hcartan, Matrix.det_fin_two]
    simp
    field_simp
    ring
  have hdet2 : cartanC2.det = q ^ (-3 : ℤ) * t ^ 2 * (1 + q ^ 6 * t ^ (-4 : ℤ)) := by
    rw [hdet1]
    simp
    field_simp
    ring
  have hinv : cartanC2⁻¹ =
      (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
        !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hcartan]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  exact ⟨hcartan, hdet1, hdet2, hinv⟩
