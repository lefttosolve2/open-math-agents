import OMAStatements.S_mse_2799567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2799567.main := by
  intro n A B l v hAB hv hB
  have key : A.mulVec (B.mulVec v) = A.mulVec v + B.mulVec v := by
    rw [Matrix.mulVec_mulVec, hAB, Matrix.add_mulVec]
  rw [hB, Matrix.mulVec_smul] at key
  have hl : l ≠ 1 := by
    rintro rfl
    rw [one_smul, one_smul] at key
    apply hv
    have h3 : v = A.mulVec v + v - A.mulVec v := by abel
    rw [h3, ← key, sub_self]
  refine ⟨hl, ?_⟩
  have hl1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl
  have h2 : (l - 1) • A.mulVec v = l • v := by
    rw [sub_smul, one_smul, key]
    abel
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hl1, one_smul]
