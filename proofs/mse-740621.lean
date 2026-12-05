import OMAStatements.S_mse_740621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_740621.main := by
  intro n A h3 h2
  obtain ⟨i, j, hij⟩ : ∃ i j, (A ^ 2) i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply h2
    ext i j
    simpa using h i j
  refine ⟨(A ^ 2).mulVec (Pi.single j 1), ?_, ?_⟩
  · intro hv
    rw [Matrix.mulVec_single_one] at hv
    apply hij
    simpa using congrFun hv i
  · rw [Matrix.mulVec_mulVec, ← pow_add, show 2 + 2 = 1 + 3 by rfl, pow_add, h3, mul_zero,
      Matrix.zero_mulVec]
