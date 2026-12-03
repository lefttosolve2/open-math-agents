import OMAStatements.S_arxiv_2212_14590
import Mathlib

/-!
The four partial derivatives of the flux are computed with HasDerivAt, so the Jacobian is
!![0, 1; c^2 - (m/n)^2, 2 m/n]. Its characteristic determinant is
(λ - m/n - c) * (λ - m/n + c), whose zeros are the two characteristic speeds.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590.main := by
  intro c n m _ hn e
  have key : ∀ A B : ℝ,
      (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) e - !![0, 1; A, B]).det = e * (e - B) - A := by
    intro A B
    rw [Matrix.det_fin_two]
    simp [Matrix.algebraMap_matrix_apply]
  have h1 : HasDerivAt (fun _ : ℝ => m) 0 n := hasDerivAt_const n m
  have h2 : HasDerivAt (fun j : ℝ => j) 1 m := hasDerivAt_id' m
  have h3 : HasDerivAt (fun ρ : ℝ => m ^ 2 / ρ + ρ * c ^ 2)
      ((0 * n - m ^ 2 * 1) / n ^ 2 + 1 * c ^ 2) n :=
    ((hasDerivAt_const n (m ^ 2)).div (hasDerivAt_id' n) hn.ne').add
      ((hasDerivAt_id' n).mul_const (c ^ 2))
  have h4 : HasDerivAt (fun j : ℝ => j ^ 2 / n + n * c ^ 2) (((2 : ℕ) : ℝ) * m ^ (2 - 1) / n) m :=
    ((hasDerivAt_pow 2 m).div_const n).add_const (n * c ^ 2)
  simp only [OMA.S_arxiv_2212_14590.fluxJacobian, OMA.S_arxiv_2212_14590.flux]
  rw [h1.deriv, h2.deriv, h3.deriv, h4.deriv, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, key,
    isUnit_iff_ne_zero, not_not]
  have hdet : e * (e - ((2 : ℕ) : ℝ) * m ^ (2 - 1) / n) - ((0 * n - m ^ 2 * 1) / n ^ 2 + 1 * c ^ 2)
      = (e - (m / n + c)) * (e - (m / n - c)) := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]
