import OMAStatements.S_mo_313368
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  let scalar : ℂ →+* MonoidAlgebra ℂ G := MonoidAlgebra.singleOneRingHom
  change scalar (1 / 2) ≠ 0 ∧
    (1 + scalar (1 / 2)) * scalar (2 / 3) = 1 ∧
    HasSum (fun n : ℕ => (-1 : ℂ)^n * (1 / 2 : ℂ)^n) (2 / 3 : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · change MonoidAlgebra.single (1 : G) (1 / 2 : ℂ) ≠ 0
    rw [ne_eq, MonoidAlgebra.single_eq_zero]
    norm_num
  · have h : (1 + (1 / 2 : ℂ)) * (2 / 3) = 1 := by norm_num
    simpa only [map_mul, map_add, map_one] using congrArg scalar h
  · have hnorm : ‖(-1 : ℂ) * (1 / 2)‖ < 1 := by
      norm_num [norm_mul, norm_div]
    have hsum := hasSum_geometric_of_norm_lt_one hnorm
    have hvalue : (1 - (-1 : ℂ) * (1 / 2))⁻¹ = (2 / 3 : ℂ) := by norm_num
    simpa only [mul_pow, hvalue] using hsum
