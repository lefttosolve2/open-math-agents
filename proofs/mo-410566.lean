import OMAStatements.S_mo_410566
import Mathlib.LinearAlgebra.Matrix.SchurComplement

-- Problem: kernel vectors (v₁, 1) of a singular block matrix (MathOverflow 410566)
-- Upstream: formal-conjectures statements/mo-410566.lean (declaration OMA.S_mo_410566.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Schur complement: det A = det A₁₁ · (α - a₂₁ · A₁₁⁻¹ a₁₂), so α = a₂₁ · A₁₁⁻¹ a₁₂; and
-- A₁₁ v₁ = -a₁₂ gives v₁ = -A₁₁⁻¹ a₁₂, so the last row a₂₁ · v₁ + α vanishes too.

namespace OMA.P410566

open OMA.S_mo_410566 Matrix

theorem schur {m : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ)
    (h11 : A11.det ≠ 0) (hA : (blockA A11 a12 a21 α).det = 0) :
    α = a21 ⬝ᵥ (A11⁻¹ *ᵥ a12) := by
  letI := A11.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h11)
  unfold blockA at hA
  rw [det_fromBlocks₁₁, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol, det_unique (_ : Matrix Unit Unit ℝ)] at hA
  rcases mul_eq_zero.1 hA with h | h
  · exact absurd h h11
  · have h' : α - a21 ⬝ᵥ (⅟A11 *ᵥ a12) = 0 := by simpa using h
    rw [invOf_eq_nonsing_inv] at h'
    linarith

end OMA.P410566

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α h11 hA v1
  have hs := OMA.P410566.schur A11 a12 a21 α h11 hA
  have hmv : (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) =
      Sum.elim (A11.mulVec v1 + a12) (fun _ => a21 ⬝ᵥ v1 + α) := by
    unfold OMA.S_mo_410566.blockA
    rw [Matrix.fromBlocks_mulVec]
    congr 1
    · funext i
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol]
    · funext u
      simp [Matrix.mulVec, dotProduct, Matrix.replicateRow, Finset.sum_apply]
  rw [hmv]
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · intro h
    have hv : v1 = -(A11⁻¹ *ᵥ a12) := by
      have e : A11⁻¹ *ᵥ (A11 *ᵥ v1) = v1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h11),
          Matrix.one_mulVec]
      rw [← e, eq_neg_iff_add_eq_zero, ← Matrix.mulVec_add, h, Matrix.mulVec_zero]
    funext x
    rcases x with i | u
    · exact congrFun h i
    · simp only [Sum.elim_inr, Pi.zero_apply]
      rw [hv, dotProduct_neg, ← hs]
      ring
