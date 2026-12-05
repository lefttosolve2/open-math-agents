import OMAStatements.S_mse_946776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_946776.main := by
  intro n A k hA hk hrow i
  have h1 : A.mulVec (fun _ => (1 : ℝ)) = fun _ => k := by
    funext j
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact hrow j
  have h2 : A⁻¹.mulVec (A.mulVec (fun _ => (1 : ℝ))) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  rw [h1] at h2
  have h3 := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct] at h3
  rw [← Finset.sum_mul] at h3
  rw [eq_div_iff hk]
  exact h3
