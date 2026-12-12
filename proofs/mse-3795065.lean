import OMAStatements.S_mse_3795065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3795065.main := by
  intro n A B h v
  constructor
  · intro hv
    have h1 : (B.conjTranspose * B).mulVec v = 0 := by
      have h3 : (B.conjTranspose * (A + B)).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      rwa [Matrix.mul_add, h, zero_add] at h3
    have h2 : B.mulVec v = 0 := by
      open scoped ComplexOrder in exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero B v).mp h1
    refine ⟨?_, h2⟩
    rw [Matrix.add_mulVec, h2, add_zero] at hv
    exact hv
  · rintro ⟨h1, h2⟩
    rw [Matrix.add_mulVec, h1, h2, add_zero]
