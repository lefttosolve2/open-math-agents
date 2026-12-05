import OMAStatements.S_mo_443809
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [A, Matrix.det_fin_two]
  obtain ⟨c, hc⟩ := h 2 A hA
  have mem : ∀ μ : ℂ, Matrix.det (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - (1 - c • A)) = 0 →
      μ ∈ spectrum ℂ (1 - c • A) := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hμ]
    exact not_isUnit_zero
  have h1 := hc (1 - c) (mem _ (by
    simp [A, Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one, Matrix.one_fin_two]))
  have h2 := hc (1 + c) (mem _ (by
    simp [A, Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one, Matrix.one_fin_two]))
  have h3 : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  have h4 : (1 - c) + (1 + c) = 2 := by ring
  rw [h4] at h3
  norm_num at h3
  linarith
