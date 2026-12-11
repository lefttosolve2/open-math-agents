import OMAStatements.S_mse_466434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_466434.main := by
  refine ⟨Polynomial.C 2 * Polynomial.X + 1, ?_, ?_⟩
  · first
      | (compute_degree!)
      | (have : (Polynomial.C (2 : ZMod 4) * Polynomial.X + 1).natDegree = 1 := by compute_degree <;> decide
         omega)
  · have h4 : (Polynomial.C (2 : ZMod 4)) * Polynomial.C 2 = 0 := by
      rw [← Polynomial.C_mul]
      have : (2 : ZMod 4) * 2 = 0 := by decide
      simp [this]
    have h5 : (Polynomial.C (2 : ZMod 4)) * Polynomial.X + Polynomial.C 2 * Polynomial.X = 0 := by
      rw [← add_mul, ← Polynomial.C_add]
      have : (2 : ZMod 4) + 2 = 0 := by decide
      simp [this]
    have h : (Polynomial.C (2 : ZMod 4) * Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1) = 1 := by
      linear_combination h5 + Polynomial.X ^ 2 * h4
    exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
