import OMAStatements.S_mo_443809
import Mathlib

-- Counterexample: A = diag(1, -1). Then 1 - c A = diag(1 - c, 1 + c) has eigenvalues
-- 1 - c and 1 + c, and |1 - c| + |1 + c| >= 2, so they cannot both be < 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 !![1, 0; 0, -1] (by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two])
  have h1 : (1 - c) ∈ spectrum ℂ (1 - c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
  have h2 : (1 + c) ∈ spectrum ℂ (1 - c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
  have e1 := hc _ h1
  have e2 := hc _ h2
  have e3 := norm_add_le (1 - c) (1 + c)
  have e4 : (1 - c) + (1 + c) = 2 := by ring
  rw [e4] at e3
  have e5 : ‖(2 : ℂ)‖ = 2 := by simp
  linarith
