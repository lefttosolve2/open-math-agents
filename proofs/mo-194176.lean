import OMAStatements.S_mo_194176
import Mathlib

/-!
Singular value decomposition of an invertible matrix through the spectral theorem: with
`B = Aᴴ * A` positive definite, `B = V Λ Vᴴ`, take `v = V` and `u = Λ^(-1/2) Vᴴ Aᴴ`.
-/

open Matrix in
open ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  set A : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hAdef
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (Units.isUnit g)
  have hP : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hinj
  set V : Matrix (Fin n) (Fin n) ℂ :=
    (hP.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hV
  have hVu : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hP.1.eigenvectorUnitary.2
  have h1 : star V * (Aᴴ * A) * V = Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    have := hP.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set s : Fin n → ℝ := fun i => Real.sqrt (hP.1.eigenvalues i) with hs
  have hs0 : ∀ i, (RCLike.ofReal (s i) : ℂ) ≠ 0 := fun i =>
    (RCLike.ofReal_ne_zero (K := ℂ)).2 (Real.sqrt_pos.2 (hP.eigenvalues_pos i)).ne'
  have h2 : ∀ i, (RCLike.ofReal ∘ hP.1.eigenvalues) i
      = (RCLike.ofReal (s i) : ℂ) * RCLike.ofReal (s i) := by
    intro i
    rw [Function.comp_apply, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_pos i).le]
  set T : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (RCLike.ofReal (s i) : ℂ)⁻¹)
    with hT
  have hTs : star T = T := by
    rw [hT, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨T * star V * Aᴴ, ?_, V, hVu, fun i => (RCLike.ofReal (s i) : ℂ)⁻¹ *
    (RCLike.ofReal ∘ hP.1.eigenvalues) i, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_mul, star_mul, star_star, hTs,
      Matrix.star_eq_conjTranspose Aᴴ, Matrix.conjTranspose_conjTranspose]
    have : T * star V * Aᴴ * (A * (V * T)) =T * (star V * (Aᴴ * A) * V) * T := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, hT]
    simp only [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    rw [h2 i, inv_mul_cancel_left₀ (hs0 i), mul_inv_cancel₀ (hs0 i)]
  · have : T * star V * Aᴴ * A * V = T * (star V * (Aᴴ * A) * V) := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, hT, Matrix.diagonal_mul_diagonal]
