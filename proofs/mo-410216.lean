import OMAStatements.S_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, by ring, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    calc Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - 2) +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (2 * Polynomial.X)
        = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 4 : ℚ) * Polynomial.C 2) *
            Polynomial.X ^ 2 - Polynomial.C (-1 / 2 : ℚ) * Polynomial.C 2 := by
          rw [h2]; ring
      _ = Polynomial.C (-1 / 2 + 1 / 4 * 2 : ℚ) * Polynomial.X ^ 2 -
          Polynomial.C (-1 / 2 * 2 : ℚ) := by
          simp only [← map_mul, ← map_add]
      _ = 1 := by norm_num
  · intro h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
    have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ)) (n := 2) (by omega)
    simp [Polynomial.coeff_X] at h0
  · intro h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
    have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ)) (n := 2) (by omega)
    simp [Polynomial.coeff_X] at h0
