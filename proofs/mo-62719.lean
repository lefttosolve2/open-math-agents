import OMAStatements.S_mo_62719
import Mathlib

/-!
Write `M := g + c • (g * J - J * g)`. Expanding both quadratic expressions and using
`Jᵀ = -J`, the difference of the two sides of the inequality at `v` is exactly `vᵀ M v`.
`M` is symmetric since `g` is and `J` is antisymmetric, so both conditions agree.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ _ c
  have key : ∀ v : Fin (2 * n) → ℝ,
      ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) - ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v))
        = v ⬝ᵥ ((g + c • (g * J - J * g)) *ᵥ v) := by
    intro v
    have h1 : v ⬝ᵥ (J *ᵥ (g *ᵥ v)) = -((J *ᵥ v) ⬝ᵥ (g *ᵥ v)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec,
        neg_dotProduct]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_sub, smul_eq_mul, h1]
    ring
  have hg' : gᵀ = g := by
    have := hg.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hM : (g + c • (g * J - J * g)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hg',
      hJ, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]
  constructor
  · intro h v hv
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hv
    rw [star_trivial] at this
    linarith [key v]
  · intro h
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM, fun v hv => ?_⟩
    rw [star_trivial]
    linarith [key v, h v hv]
