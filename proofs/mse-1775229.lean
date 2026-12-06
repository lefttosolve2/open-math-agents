import OMAStatements.S_mse_1775229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1775229.main := by
  intro n A hA z
  have key : A.mulVec (A.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  refine ⟨(1 / 2 : ℝ) • (z + A.mulVec z), (1 / 2 : ℝ) • (z - A.mulVec z), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, key, add_comm]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, key, ← smul_neg, neg_sub]
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · intro x' y' hx hy hxy
    subst hxy
    have hAz : A.mulVec (x' + y') = x' - y' := by
      rw [Matrix.mulVec_add, hx, hy, sub_eq_add_neg]
    rw [hAz]
    constructor
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
