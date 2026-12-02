import OMAStatements.S_mo_313368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  refine ⟨?_, ?_, ?_⟩
  · show MonoidAlgebra.single (1 : G) (1 / 2 : ℂ) ≠ 0
    rw [MonoidAlgebra.single_ne_zero]
    norm_num
  · show (1 + MonoidAlgebra.single (1 : G) (1 / 2 : ℂ)) * MonoidAlgebra.single (1 : G) (2 / 3 : ℂ) = 1
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single]
    norm_num
  · have h1 := hasSum_geometric_of_norm_lt_one (ξ := (-1 / 2 : ℂ)) (by norm_num)
    have e : (1 - (-1 / 2 : ℂ))⁻¹ = 2 / 3 := by norm_num
    rw [e] at h1
    have hf : (fun n : ℕ => (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) = fun n : ℕ => (-1 / 2 : ℂ) ^ n := by
      funext n
      rw [← mul_pow]
      norm_num
    rw [hf]
    exact h1
