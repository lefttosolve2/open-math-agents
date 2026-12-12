import OMAStatements.S_mo_410216

-- Problem: mo-410216
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  show IsCoprime ((X : ℚ[X]) ^ 2 - 2) (2 * X) ∧
    (((X : ℚ[X]) ^ 2 - 2) ^ 2 + (2 * X) ^ 2 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)) ∧
    ¬ IsUnit ((X : ℚ[X]) ^ 2 - 2 * X + 2) ∧ ¬ IsUnit ((X : ℚ[X]) ^ 2 + 2 * X + 2)
  have hc : (2 : ℚ[X]) * C (1 / 2) = 1 := by
    rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨-C (1 / 2), C (1 / 2) * C (1 / 2) * X, ?_⟩
    linear_combination (1 + C (1 / 2) * X ^ 2) * hc
  · ring
  · intro hu
    have hd : ((X : ℚ[X]) ^ 2 - 2 * X + 2).natDegree = 2 := by compute_degree!
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro hu
    have hd : ((X : ℚ[X]) ^ 2 + 2 * X + 2).natDegree = 2 := by compute_degree!
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
