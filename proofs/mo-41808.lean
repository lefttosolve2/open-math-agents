import OMAStatements.S_mo_41808
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  intro h U D X S
  have hspec : (U : Matrix (Fin n) (Fin n) ℝ) * diagonal h.eigenvalues
      * (star U : Matrix (Fin n) (Fin n) ℝ) = M := by
    have h1 := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1
    exact h1.symm
  have hnn : ∀ i, 0 ≤ h.eigenvalues i := fun i => hM.eigenvalues_nonneg i
  have hDD : D * D = diagonal h.eigenvalues := by
    show diagonal (Real.sqrt ∘ h.eigenvalues) * diagonal (Real.sqrt ∘ h.eigenvalues) = _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hnn i)
  have hDt : Dᵀ = D := diagonal_transpose _
  have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hstar : (star U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hstar' : (star U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    rw [Matrix.star_eq_conjTranspose]
  refine ⟨?_, ?_, ?_⟩
  · show (U : Matrix (Fin n) (Fin n) ℝ) * D * ((U : Matrix (Fin n) (Fin n) ℝ) * D)ᵀ = M
    rw [transpose_mul, hDt, ← hstar, ← Matrix.mul_assoc,
      Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ) D D, hDD]
    exact hspec
  · show ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
    rw [hstar']
    have hD : D.PosSemidef := PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
    exact hD.mul_mul_conjTranspose_same _
  · show (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)
      * ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)) = M
    have e : (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)
        * ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ)
          * (D * ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) * D)
          * (star U : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hUU, Matrix.mul_one, hDD]
    exact hspec
