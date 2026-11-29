import OMAStatements.S_mo_224546
import Mathlib

open OMA.S_mo_224546 Matrix MatrixOrder

private theorem L {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Diagonalizable M ↔ ∃ X : Matrix ι ι ℝ, X.PosDef ∧ X * M = Mᵀ * X := by
  constructor
  · rintro ⟨S, d, hS⟩
    refine ⟨(S : Matrix ι ι ℝ)ᴴ * S, Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_iff_isUnit.mpr S.isUnit), ?_⟩
    have h2 : Mᴴ * (S : Matrix ι ι ℝ)ᴴ = (S : Matrix ι ι ℝ)ᴴ * (Matrix.diagonal d)ᴴ := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hS]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h2 ⊢
    rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc Mᵀ, h2, Matrix.mul_assoc]
    simp [Matrix.diagonal_transpose]
  · rintro ⟨X, hX, hXM⟩
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.posSemidef.nonneg
    have hBu : IsUnit B := by
      have hu := hX.isUnit
      rw [hB] at hu
      exact isUnit_of_mul_isUnit_right hu
    obtain ⟨Bu, hBu'⟩ := hBu
    rw [Matrix.star_eq_conjTranspose] at hB
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hB] at hXM
    set C : Matrix ι ι ℝ := ((Bu⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) with hC
    have e1 : B * C = 1 := by rw [hC, ← hBu']; exact Units.mul_inv Bu
    have e2 : C * B = 1 := by rw [hC, ← hBu']; exact Units.inv_mul Bu
    have e3 : Cᴴ * Bᴴ = 1 := by rw [← Matrix.conjTranspose_mul, e1, Matrix.conjTranspose_one]
    set N : Matrix ι ι ℝ := B * M * C with hNdef
    have hN : N.IsHermitian := by
      have k1 : Cᴴ * (Bᴴ * B * M) * C = B * M * C := by
        calc Cᴴ * (Bᴴ * B * M) * C = (Cᴴ * Bᴴ) * B * M * C := by simp only [Matrix.mul_assoc]
          _ = B * M * C := by rw [e3, Matrix.one_mul]
      have k2 : Cᴴ * (Mᴴ * (Bᴴ * B)) * C = Cᴴ * Mᴴ * Bᴴ := by
        calc Cᴴ * (Mᴴ * (Bᴴ * B)) * C = Cᴴ * Mᴴ * Bᴴ * (B * C) := by simp only [Matrix.mul_assoc]
          _ = Cᴴ * Mᴴ * Bᴴ := by rw [e1, Matrix.mul_one]
      have k3 : Nᴴ = Cᴴ * Mᴴ * Bᴴ := by
        simp only [hNdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hh : Bᴴ * B * M = Mᴴ * (Bᴴ * B) := hXM
      show Nᴴ = N
      rw [k3, ← k2, ← hh, k1]
    set U : Matrix ι ι ℝ := (hN.eigenvectorUnitary : Matrix ι ι ℝ) with hU
    have u1 : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
    have u2 : U * star U = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
    have spec : N = U * Matrix.diagonal (fun i => hN.eigenvalues i) * star U := by
      have := hN.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      simpa using this
    let S : (Matrix ι ι ℝ)ˣ := ⟨star U * B, C * U, by
      calc star U * B * (C * U) = star U * (B * C) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [e1, Matrix.mul_one, u1], by
      calc C * U * (star U * B) = C * (U * star U) * B := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [u2, Matrix.mul_one, e2]⟩
    refine ⟨S, fun i => hN.eigenvalues i, ?_⟩
    show star U * B * M = Matrix.diagonal (fun i => hN.eigenvalues i) * (star U * B)
    have nb : N * B = B * M := by
      calc N * B = B * M * (C * B) := by simp only [hNdef, Matrix.mul_assoc]
        _ = B * M := by rw [e2, Matrix.mul_one]
    calc star U * B * M = star U * (B * M) := by rw [Matrix.mul_assoc]
      _ = star U * (N * B) := by rw [nb]
      _ = star U * (U * Matrix.diagonal (fun i => hN.eigenvalues i) * star U * B) := by rw [← spec]
      _ = (star U * U) * Matrix.diagonal (fun i => hN.eigenvalues i) * (star U * B) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [u1, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_224546.main := by
  intro m n a d B
  show _ ↔ _
  rw [L]
  have hMt : (Matrix.fromBlocks (Matrix.diagonal a) B (-Bᵀ) (Matrix.diagonal d))ᵀ =
      Matrix.fromBlocks (Matrix.diagonal a) (-B) Bᵀ (Matrix.diagonal d) := by
    rw [Matrix.fromBlocks_transpose]; simp [Matrix.diagonal_transpose]
  rw [hMt]
  constructor
  · rintro ⟨X, hX, hXM⟩
    have hs : Xᵀ = X := by
      have := hX.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hX' : X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₁₂ᵀ X.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
      congr 1
      ext i j
      have := congrFun (congrFun hs (Sum.inr i)) (Sum.inl j)
      simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.transpose_apply] using this.symm
    refine ⟨X.toBlocks₁₁, X.toBlocks₁₂, X.toBlocks₂₂, hX' ▸ hX, ?_⟩
    rw [hX'] at hXM
    simp only [Matrix.fromBlocks_multiply] at hXM
    obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 hXM
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using e1
    · simpa [sub_eq_add_neg] using e2
    · simpa [sub_eq_add_neg] using e3
    · simpa [sub_eq_add_neg] using e4
  · rintro ⟨P, R, Q, hX, e1, e2, e3, e4⟩
    refine ⟨_, hX, ?_⟩
    simp only [Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using e1
    · simpa [sub_eq_add_neg] using e2
    · simpa [sub_eq_add_neg] using e3
    · simpa [sub_eq_add_neg] using e4
