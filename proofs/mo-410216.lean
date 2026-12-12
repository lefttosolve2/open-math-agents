import OMAStatements.S_mo_410216

open OMA.S_mo_410216


theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨-(Polynomial.C (1 / 2 : ℚ)), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    rw [← Polynomial.C_ofNat (R := ℚ) 2]
    ring_nf
    simp only [mul_assoc, ← Polynomial.C_mul]
    norm_num
  · ring
  · rw [Polynomial.isUnit_iff_degree_eq_zero]
    have h : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).degree = 2 := by
      compute_degree!
    rw [h]
    norm_num
  · rw [Polynomial.isUnit_iff_degree_eq_zero]
    have h : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).degree = 2 := by
      compute_degree!
    rw [h]
    norm_num
