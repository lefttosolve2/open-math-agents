import OMAStatements.S_mo_313368
import Mathlib

-- Problem: inverse in the group algebra
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- (1 + 1/2) * (2/3) = 1 in the coefficient of the unit element, and a geometric series.

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  refine ⟨?_, ?_, ?_⟩
  · show MonoidAlgebra.single (1 : G) (1 / 2 : ℂ) ≠ 0
    rw [Ne, MonoidAlgebra.single_eq_zero]
    norm_num
  · show (1 + MonoidAlgebra.single (1 : G) (1 / 2 : ℂ)) * MonoidAlgebra.single (1 : G) (2 / 3 : ℂ)
      = 1
    rw [MonoidAlgebra.one_def, add_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, ← MonoidAlgebra.single_add]
    norm_num
  · have h := hasSum_geometric_of_norm_lt_one (ξ := (-1 / 2 : ℂ)) (by
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num)
    have e : (fun n : ℕ => (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) = fun n => (-1 / 2 : ℂ) ^ n := by
      funext n
      rw [← mul_pow]
      congr 1
      norm_num
    have e2 : (2 / 3 : ℂ) = (1 - -1 / 2)⁻¹ := by norm_num
    rw [e, e2]
    exact h
