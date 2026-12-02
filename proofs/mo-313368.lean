import OMAStatements.S_mo_313368
import Mathlib

open OMA.S_mo_313368 in
theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  refine ⟨?_, ?_, ?_⟩
  · simp [a]
  · simp only [a, b, MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, mul_one]
    norm_num
  · have h : ‖(-1/2 : ℂ)‖ < 1 := by norm_num
    have e : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = fun n => (-1/2 : ℂ)^n := by
      funext n; rw [← mul_pow]; norm_num
    rw [e]
    have := hasSum_geometric_of_norm_lt_one h
    rwa [show (1 - (-1/2:ℂ))⁻¹ = 2/3 by norm_num] at this
