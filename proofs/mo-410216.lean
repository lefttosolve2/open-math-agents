import OMAStatements.S_mo_410216

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨C (-1 / 2 : ℚ), C (1 / 4 : ℚ) * X, ?_⟩
    have h1 : (C (-1 / 2 : ℚ)) * (X ^ 2 - 2) + (C (1 / 4 : ℚ) * X) * (2 * X) =
        C (-1 / 2 : ℚ) * X ^ 2 - C (-1 / 2 : ℚ) * 2 + C (1 / 4 : ℚ) * 2 * X ^ 2 := by ring
    rw [h1]
    have h2 : (C (-1 / 2 : ℚ)) * 2 = C (-1 : ℚ) := by
      rw [show (2 : Polynomial ℚ) = C 2 from rfl, ← map_mul]; norm_num
    have h3 : (C (1 / 4 : ℚ)) * 2 = C (1 / 2 : ℚ) := by
      rw [show (2 : Polynomial ℚ) = C 2 from rfl, ← map_mul]; norm_num
    rw [h2, h3]
    have h4 : C (-1 / 2 : ℚ) * X ^ 2 - C (-1 : ℚ) + C (1 / 2 : ℚ) * X ^ 2 =
        (C (-1 / 2 : ℚ) + C (1 / 2 : ℚ)) * X ^ 2 - C (-1 : ℚ) := by ring
    rw [h4, ← map_add]
    norm_num
  · ring
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg2 : (X ^ 2 - 2 * X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg2 : (X ^ 2 + 2 * X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
