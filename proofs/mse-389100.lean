import OMAStatements.S_mse_389100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_389100.main := by
  intro n A hA hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have e : (A ^ 2 + 1).mulVec v = A.mulVec (A.mulVec v) + v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, sq, ← Matrix.mulVec_mulVec]
  have h1 : dotProduct v ((A ^ 2 + 1).mulVec v) = 0 := by rw [h0, dotProduct_zero]
  rw [e, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA] at h1
  have p1 : 0 ≤ dotProduct (A.mulVec v) (A.mulVec v) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have p2 : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have h2 : dotProduct v v = 0 := by linarith
  exact hv (dotProduct_self_eq_zero.mp h2)
