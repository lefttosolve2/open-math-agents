import OMAStatements.S_arxiv_2208_12912
import Mathlib

/-! Proof. For `R ∈ SO(3)` the adjugate is `Rᵀ`, and the cofactor identity
`(A x) × (A y) = adj(A)ᵀ (x × y)` gives `R (a × Rᵀ v) = (R a) × v`; also
`a ⬝ (Rᵀ v) = (R a) ⬝ v` and `R (Rᵀ v) = v`. Rodrigues' formula is linear in these terms. -/

namespace OMA.P2208_12912

open Matrix OMA.S_arxiv_2208_12912


lemma cof (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (A *ᵥ x) ⨯₃ (A *ᵥ y) = (A.adjugate)ᵀ *ᵥ (x ⨯₃ y) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three,
      transpose_apply] <;> ring

lemma adj_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.adjugate = Rᵀ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR
  obtain ⟨h1, h2⟩ := hR
  have h3 : R * R.adjugate = 1 := by rw [Matrix.mul_adjugate, h2, one_smul]
  have h1' : R * Rᵀ = 1 := by simpa using h1
  have hinv : Rᵀ * R = 1 := mul_eq_one_comm.mp h1'
  calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [hinv, Matrix.one_mul]
    _ = Rᵀ * (R * R.adjugate) := by rw [Matrix.mul_assoc]
    _ = Rᵀ := by rw [h3, Matrix.mul_one]

theorem main' : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (a : Fin 3 → ℝ), a ⬝ᵥ a = 1 → ∀ (θ : ℝ) (v : Fin 3 → ℝ),
      rotate (R *ᵥ a) θ v = R *ᵥ rotate a θ (Rᵀ *ᵥ v) := by
  intro R hR a _ θ v
  have hadj := adj_eq hR
  have hRRt : R * Rᵀ = 1 := by
    have := hR; rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at this
    simpa using this.1
  have hv : R *ᵥ (Rᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  have hcross : R *ᵥ (a ⨯₃ (Rᵀ *ᵥ v)) = (R *ᵥ a) ⨯₃ v := by
    conv_rhs => rw [← hv]
    rw [cof, hadj, Matrix.transpose_transpose]
  have hdot : a ⬝ᵥ (Rᵀ *ᵥ v) = (R *ᵥ a) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold rotate
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hv, hcross, hdot]

end OMA.P2208_12912

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912.main := OMA.P2208_12912.main'
