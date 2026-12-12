import OMAStatements.S_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, by ring, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    have h2 : (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) := (Polynomial.C_ofNat 2).symm
    have h1 : (1 : Polynomial ℚ) = Polynomial.C (1 : ℚ) := (Polynomial.C_1).symm
    rw [h2, h1]
    have hcalc : Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C 2) +
        Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (Polynomial.C 2 * Polynomial.X) =
        Polynomial.C ((-1 / 2 : ℚ) + (1 / 4 : ℚ) * 2) * Polynomial.X ^ 2 +
        Polynomial.C (-((-1 / 2 : ℚ) * 2)) := by
      simp only [map_add, map_mul, map_neg]
      ring
    rw [hcalc]
    norm_num
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
