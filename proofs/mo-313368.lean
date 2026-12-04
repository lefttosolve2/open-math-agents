import OMAStatements.S_mo_313368
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  have h1 : (1 : MonoidAlgebra ℂ G) + a = MonoidAlgebra.single 1 (3/2) := by
    rw [MonoidAlgebra.one_def]
    simp only [a]
    rw [← MonoidAlgebra.single_add]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [a]
  · rw [h1, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
    norm_num
  · have e : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = fun n => (-1/2 : ℂ)^n := by
      funext n; rw [← mul_pow]; norm_num
    have e2 : (2/3 : ℂ) = (1 - (-1/2))⁻¹ := by norm_num
    rw [e, e2]
    exact hasSum_geometric_of_norm_lt_one (show ‖(-1/2:ℂ)‖ < 1 by norm_num)
