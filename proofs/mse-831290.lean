import OMAStatements.S_mse_831290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_831290.main := by
  intro n K _ A h3 hS
  obtain ⟨i, j, hij⟩ : ∃ i j, (1 + A + A ^ 2 : Matrix (Fin n) (Fin n) K) i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hS
    ext i j
    rw [Matrix.zero_apply]
    exact h i j
  refine ⟨(1 + A + A ^ 2 : Matrix (Fin n) (Fin n) K).mulVec (Pi.single j 1), ?_, ?_⟩
  · intro hv
    rw [Matrix.mulVec_single_one] at hv
    exact hij (congrFun hv i)
  · rw [Matrix.mulVec_mulVec]
    congr 1
    calc A * (1 + A + A ^ 2 : Matrix (Fin n) (Fin n) K) = A + A ^ 2 + A ^ 3 := by noncomm_ring
      _ = 1 + A + A ^ 2 := by
        rw [h3]
        abel
