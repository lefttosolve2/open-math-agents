import OMAStatements.S_mse_1362324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1362324.main := by
  intro K _ n A hA
  have hdet : A.det = 0 := by
    by_contra h
    exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨w, hw, hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hw
  refine ⟨⟨Matrix.of fun i _ => v i, ?_, ?_⟩, ⟨Matrix.of fun _ j => w j, ?_, ?_⟩⟩
  · intro h
    have h1 := congrFun (congrFun h i0) i0
    simp only [Matrix.of_apply, Matrix.zero_apply] at h1
    exact hi0 h1
  · ext i j
    have h1 := congrFun hAv i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  · intro h
    have h1 := congrFun (congrFun h j0) j0
    simp only [Matrix.of_apply, Matrix.zero_apply] at h1
    exact hj0 h1
  · ext i j
    have h1 := congrFun hwA j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h1
