import OMAStatements.S_mo_410216
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨C (-1/2), C (1/4) * X, ?_⟩
    have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
    rw [h2]
    have e : C (-1/2 : ℚ) * (X ^ 2 - C 2) + C (1/4) * X * (C 2 * X) =
        C (-1/2 * -2) + (C (-1/2) + C (1/4 * 2)) * X ^ 2 := by
      simp only [map_mul, map_neg]; ring
    rw [e]
    norm_num
  · ring
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 := by
      show ((Polynomial.X : ℚ[X]) ^ 2 - 2 * Polynomial.X + 2).natDegree = 2
      compute_degree!
    omega
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by
      show ((Polynomial.X : ℚ[X]) ^ 2 + 2 * Polynomial.X + 2).natDegree = 2
      compute_degree!
    omega
