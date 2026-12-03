import OMAStatements.S_arxiv_2212_14590
import Mathlib

open OMA.S_arxiv_2212_14590
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590.main := by
  intro c n m hc hn e
  have hJ : fluxJacobian c n m = !![0, 1; c ^ 2 - m ^ 2 / n ^ 2, 2 * m / n] := by
    simp only [fluxJacobian, flux]
    have d1 : deriv (fun _ : ℝ => m) n = 0 := deriv_const _ _
    have d2 : deriv (fun j : ℝ => j) m = 1 := by simp
    have d3 : deriv (fun ρ : ℝ => m ^ 2 / ρ + ρ * c ^ 2) n = c ^ 2 - m ^ 2 / n ^ 2 := by
      have h1 := (hasDerivAt_inv (ne_of_gt hn)).const_mul (m ^ 2)
      have h2 := (hasDerivAt_id n).mul_const (c ^ 2)
      have h3 := h1.add h2
      have e : (fun ρ : ℝ => m ^ 2 / ρ + ρ * c ^ 2) = (fun y => m ^ 2 * y⁻¹) + (fun y => id y * c ^ 2) := by
        funext ρ; simp [div_eq_mul_inv]
      rw [e, h3.deriv]; simp; ring
    have d4 : deriv (fun j : ℝ => j ^ 2 / n + n * c ^ 2) m = 2 * m / n := by
      have h1 := ((hasDerivAt_pow 2 m).div_const n).add_const (n * c ^ 2)
      rw [h1.deriv]; push_cast; ring
    rw [d1, d2, d3, d4]
  have hdet : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) e - !![0, 1; c ^ 2 - m ^ 2 / n ^ 2, 2 * m / n]).det
      = (e - (m / n + c)) * (e - (m / n - c)) := by
    rw [Matrix.det_fin_two]
    simp [Algebra.algebraMap_eq_smul_one]
    field_simp
    ring
  rw [hJ, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
