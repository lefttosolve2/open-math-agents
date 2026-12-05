import OMAStatements.S_mo_443809
import Mathlib
open OMA.S_mo_443809
namespace OMAAux_S_mo_443809

theorem main_aux : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsUnit A →
      ∃ c : ℂ, ∀ μ ∈ spectrum ℂ (1 - c • A), ‖μ‖ < 1) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hA : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det A).mpr
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  obtain ⟨c, hc⟩ := h 2 A hA
  have e : 1 - c • A = Matrix.diagonal ![1 - c, 1 + c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal]
  rw [e, spectrum_diagonal] at hc
  have h0 := hc (1 - c) ⟨0, by simp⟩
  have h1 := hc (1 + c) ⟨1, by simp⟩
  have h2 := norm_add_le (1 - c) (1 + c)
  have two : (1 - c) + (1 + c) = 2 := by ring
  rw [two, Complex.norm_two] at h2
  linarith
end OMAAux_S_mo_443809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by exact @OMAAux_S_mo_443809.main_aux
