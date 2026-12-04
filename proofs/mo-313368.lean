import OMAStatements.S_mo_313368
import Mathlib

-- 1 + a = (3/2) e and b = (2/3) e, so the product is e = 1. The scalar series is
-- geometric with ratio -1/2 and sum 1/(1 + 1/2) = 2/3.

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [a] at h
  · show (1 + MonoidAlgebra.single (1 : G) (1/2 : ℂ)) * MonoidAlgebra.single (1 : G) (2/3 : ℂ) = 1
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single]
    norm_num
  · have h : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = fun n : ℕ => (-(1/2) : ℂ) ^ n := by
      funext n
      rw [← mul_pow]
      norm_num
    rw [h]
    have hs := hasSum_geometric_of_norm_lt_one (ξ := (-(1/2) : ℂ)) (by rw [norm_neg]; norm_num)
    have e : (2/3 : ℂ) = (1 - -(1/2))⁻¹ := by norm_num
    rw [e]
    exact hs
