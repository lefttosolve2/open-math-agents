import OMAStatements.S_mo_410216

-- Proof of mo-410216 over ℚ[X]: (-1/2) * (X^2 - 2) + (X/4) * (2X) = 1 gives coprimality; the
-- factorisation is a ring identity; both quadratic factors have degree 2, so neither is a unit.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  intro Y
  simp only [Y]
  refine ⟨⟨C (-1 / 2 : ℚ), C (1 / 4 : ℚ) * X, ?_⟩, by ring, ?_, ?_⟩
  · have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
    rw [h2]
    have e : C (-1 / 2 : ℚ) * (X ^ 2 - C 2) + C (1 / 4) * X * (C 2 * X) =
        C (-1 / 2 * -2 : ℚ) + C (-1 / 2 + 1 / 4 * 2 : ℚ) * X ^ 2 := by
      simp only [map_mul, map_add, map_neg]
      ring
    rw [e]
    norm_num
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
