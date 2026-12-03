import OMAStatements.S_arxiv_2205_03760
import Mathlib

/-!
For every real matrix `M` and `γ > 0` the matrix `Mᵀ M + γ I` is invertible: if it kills `x` then
`0 = x · (Mᵀ M + γ I) x = |M x|² + γ |x|²`, so `x = 0`. This gives the two bijections. The
identity `(Sᵀ S + γ I) Sᵀ = Sᵀ (S Sᵀ + γ I)` gives `Sᵀ B⁻¹ = A⁻¹ Sᵀ`, the formula for the vector
is its entrywise form, and `S A⁻¹ Sᵀ = S Sᵀ B⁻¹ = (B - γ I) B⁻¹ = I - γ B⁻¹`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ
  have key : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ),
      IsUnit (Mᵀ * M + γ • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by
    intro p q M
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have h0 : (Mᵀ * M + γ • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have h1 : (v - w) ⬝ᵥ ((Mᵀ * M + γ • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ (v - w)) = 0 := by
      rw [h0, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, smul_eq_mul] at h1
    have h2 : 0 ≤ (M *ᵥ (v - w)) ⬝ᵥ (M *ᵥ (v - w)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h3 : 0 ≤ (v - w) ⬝ᵥ (v - w) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h5 : γ * ((v - w) ⬝ᵥ (v - w)) = 0 := by
      linarith [mul_nonneg hγ.le h3]
    rcases mul_eq_zero.mp h5 with h | h
    · exact absurd h hγ.ne'
    · exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h)
  have hbij : ∀ (k : ℕ) (C : Matrix (Fin k) (Fin k) ℝ), IsUnit C.det →
      Function.Bijective C.mulVec := by
    intro k C hC
    refine Function.bijective_iff_has_inverse.mpr ⟨C⁻¹.mulVec, fun v => ?_, fun v => ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC, Matrix.one_mulVec]
  have main : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ),
      A = Sᵀ * S + γ • (1 : Matrix (Fin n) (Fin n) ℝ) →
      B = S * Sᵀ + γ • (1 : Matrix (Fin m) (Fin m) ℝ) →
      Function.Bijective A.mulVec ∧ Function.Bijective B.mulVec ∧
      Sᵀ * B⁻¹ = A⁻¹ * Sᵀ ∧
      (∀ c : Fin m → ℝ, (A⁻¹ * Sᵀ) *ᵥ c = fun j => ∑ i, S i j * (B⁻¹ *ᵥ c) i) ∧
      1 - S * A⁻¹ * Sᵀ = γ • B⁻¹ := by
    intro A B hA hB
    have hAu : IsUnit A.det := by
      rw [hA]
      exact key m n S
    have hBu : IsUnit B.det := by
      rw [hB]
      have h := key n m Sᵀ
      rwa [Matrix.transpose_transpose] at h
    have hcomm : A * Sᵀ = Sᵀ * B := by
      rw [hA, hB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have h3 : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
      calc Sᵀ * B⁻¹ = A⁻¹ * A * Sᵀ * B⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul]
        _ = A⁻¹ * (Sᵀ * B) * B⁻¹ := by rw [Matrix.mul_assoc A⁻¹ A, hcomm]
        _ = A⁻¹ * Sᵀ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
              Matrix.mul_one]
    refine ⟨hbij n A hAu, hbij m B hBu, h3, ?_, ?_⟩
    · intro c
      rw [← h3, ← Matrix.mulVec_mulVec]
      rfl
    · have hQ : S * Sᵀ = B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        rw [hB, add_sub_cancel_right]
      rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc, hQ, Matrix.sub_mul,
        Matrix.mul_nonsing_inv _ hBu, Matrix.smul_mul, Matrix.one_mul]
      exact sub_sub_cancel _ _
  intro Q A B
  exact main A B rfl rfl
