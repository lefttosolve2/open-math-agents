import OMAStatements.S_mse_994224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_994224.main := by
  intro m n A b hb ⟨S, hS⟩
  have h0 : (0 : Fin n → ℝ) ∈ (S : Set (Fin n → ℝ)) := S.zero_mem
  rw [hS] at h0
  have h1 : A.mulVec 0 = b := h0
  rw [Matrix.mulVec_zero] at h1
  exact hb h1.symm
