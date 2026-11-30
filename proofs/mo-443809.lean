import OMAStatements.S_mo_443809
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Diagonal

-- A = diag(1, -1): for every c, both 1 - c and 1 + c are eigenvalues of I - cA, and
-- ‖1 - c‖ + ‖1 + c‖ ≥ ‖2‖ = 2, so they cannot both lie in the open unit disk.

namespace OMA.P443809

def A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem A_unit : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [A]

theorem mem (c μ : ℂ) (h : μ = 1 - c ∨ μ = 1 + c) : μ ∈ spectrum ℂ (1 - c • A) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.algebraMap_eq_diagonal,
    Matrix.det_fin_two]
  rcases h with rfl | rfl <;> simp [A, Matrix.one_apply]

end OMA.P443809

open OMA.P443809 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 A A_unit
  have h1 := hc _ (mem c (1 - c) (Or.inl rfl))
  have h2 := hc _ (mem c (1 + c) (Or.inr rfl))
  have h3 := norm_add_le (1 - c) (1 + c)
  rw [show 1 - c + (1 + c) = (2 : ℂ) by ring] at h3
  have : ‖(2 : ℂ)‖ = 2 := by simp
  linarith
