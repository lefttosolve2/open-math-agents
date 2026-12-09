import OMAStatements.S_mse_1623934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1623934.main := by
  intro n A h
  have hd : ∀ i, A i i = 0 := by
    intro i
    have := h (Pi.single i 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  ext i j
  have := h (Pi.single i 1 + Pi.single j 1)
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib] at this
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  linarith [hd i, hd j]
