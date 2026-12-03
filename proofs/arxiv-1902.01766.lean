import OMAStatements.S_arxiv_1902_01766

namespace OMA.X_arxiv_1902_01766

open Matrix

theorem X_main :
    ∀ (n k s : ℕ)
      (A B : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin s) ℂ)
      (U₁ U₂ : Matrix (Fin s) (Fin k) ℂ)
      (W : Matrix (Fin n ⊕ Fin n) (Fin (k + 1)) ℂ)
      (H : Matrix (Fin (k + 1)) (Fin k) ℂ)
      (hQ : Qᴴ * Q = 1) (hW : Wᴴ * W = 1)
      (hnest : fromRows (Q * U₁) (Q * U₂) = W.submatrix id Fin.castSucc)
      (hArnoldi : fromBlocks A B 1 0 * fromRows (Q * U₁) (Q * U₂) = W * H)
      (hH : ∀ i j, j.val + 1 < i.val → H i j = 0),
      ∀ i j : Fin k, j.val + 1 < i.val →
        (U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁) i j = 0 := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  set X : Matrix (Fin n ⊕ Fin n) (Fin k) ℂ := fromRows (Q * U₁) (Q * U₂) with hXdef
  set Y : Matrix (Fin n ⊕ Fin n) (Fin k) ℂ := fromBlocks A B 1 0 * X with hYdef
  have hY : Y = fromRows (A * (Q * U₁) + B * (Q * U₂)) (Q * U₁) := by
    rw [hYdef, hXdef, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hXc : Xᴴ = fromCols (Q * U₁)ᴴ (Q * U₂)ᴴ := conjTranspose_fromRows_eq_fromCols_conjTranspose _ _
  have hE : Xᴴ * Y = U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ := by
    rw [hY, hXc, fromCols_mul_fromRows, conjTranspose_mul, conjTranspose_mul]
    congr 1
    rw [Matrix.mul_assoc U₂ᴴ, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  have hXW : Xᴴ = Wᴴ.submatrix Fin.castSucc id := by
    rw [hnest, conjTranspose_submatrix]
  have hYW : Y = W * H := hArnoldi
  rw [← hE, hXW, hYW]
  have : ((Wᴴ.submatrix Fin.castSucc id) * (W * H)) i j = (Wᴴ * (W * H)) (Fin.castSucc i) j := rfl
  rw [this, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  exact hH _ _ (by simpa using hij)

end OMA.X_arxiv_1902_01766

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := OMA.X_arxiv_1902_01766.X_main
