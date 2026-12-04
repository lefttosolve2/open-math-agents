import OMAStatements.S_mo_313368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · exact MonoidAlgebra.single_ne_zero.mpr (by norm_num)
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    norm_num
  · have hn : ‖(-1/2 : ℂ)‖ < 1 := by
      rw [norm_div]
      norm_num
    have h := hasSum_geometric_of_norm_lt_one hn
    have hf : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = fun n : ℕ => (-1/2 : ℂ)^n := by
      funext n
      rw [← mul_pow]
      norm_num
    have hv : (2/3 : ℂ) = (1 - (-1/2 : ℂ))⁻¹ := by norm_num
    rw [hf, hv]
    exact h
