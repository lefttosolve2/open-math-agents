import OMAStatements.S_mo_41808
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  let h := hM.isHermitian
  let U := h.eigenvectorUnitary
  let D := diagonal (Real.sqrt ∘ h.eigenvalues)
  let f := conjStarAlgAut ℝ _ U
  have hD : D * D = diagonal h.eigenvalues := by
    rw [show D = diagonal (Real.sqrt ∘ h.eigenvalues) from rfl, diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
  have hM' : M = f (diagonal h.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem
  have hDstar : star D = D := by
    change (diagonal (Real.sqrt ∘ h.eigenvalues))ᴴ = _
    simp [D]
  change ((U : Matrix (Fin n) (Fin n) ℝ) * D) * ((U : Matrix (Fin n) (Fin n) ℝ) * D)ᵀ = M ∧
    (f D).PosSemidef ∧ f D * f D = M
  have hS : f D * f D = M := by rw [← map_mul, hD, ← hM']
  refine ⟨?_, ?_, hS⟩
  · calc
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * D) *
          star ((U : Matrix (Fin n) (Fin n) ℝ) * D) := by
        simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      _ = f (D * D) := by
        simp only [f, star_mul, hDstar, conjStarAlgAut_apply, mul_assoc]
      _ = M := (congrArg f hD).trans hM'.symm
  · have hpos : D.PosSemidef := posSemidef_diagonal_iff.mpr
      (by intro i; exact Real.sqrt_nonneg _)
    simpa [f, conjStarAlgAut_apply, coe_star] using
      (isUnit_coe.posSemidef_star_right_conjugate_iff.mpr hpos)
