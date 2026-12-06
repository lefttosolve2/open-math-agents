import OMAStatements.S_arxiv_2512_00819

/-!
# Proof of arxiv-2512.00819

Proves Proposition 5.1 / Equation (25) of arXiv:2512.00819 (`rHat` equals the
block-diagonal matrix whose blocks are integer powers of `omega`): evaluates
`(omega qHalf n ^ twiceWeight m i)` via `Units.map` and `Matrix.diagonalRingHom`
into a diagonal matrix, then compares entries via `ext` and `Int.mul_comm`.
-/

namespace OMA.P_arxiv_2512_00819

open OMA.S_arxiv_2512_00819

private theorem omega_zpow_eq_diagonal {F : Type*} [Field F]
    (qHalf : Fˣ) (n : ℕ) (z : ℤ) :
    ((omega qHalf n ^ z : (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
    Matrix.diagonal fun j => (↑(qHalf ^ (twiceWeight n j * z)) : F) := by
  have hunit : omega qHalf n ^ z =
      Units.map (Matrix.diagonalRingHom (Fin (n + 1)) F).toMonoidHom
        (diagonalWeights qHalf n ^ z) := by
    simp [omega, map_zpow]
  rw [hunit, Units.coe_map]
  change Matrix.diagonalRingHom (Fin (n + 1)) F ↑(diagonalWeights qHalf n ^ z) = _
  rw [Matrix.diagonalRingHom_apply]
  congr 1
  ext j
  simp only [Units.val_zpow_eq_zpow_val, Pi.pow_apply, diagonalWeights]
  rw [zpow_mul]

end OMA.P_arxiv_2512_00819

open OMA.S_arxiv_2512_00819 OMA.P_arxiv_2512_00819 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ q qHalf _ _ m n _ _
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [rHat, omega_zpow_eq_diagonal, Matrix.blockDiagonal_apply,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj
    simp [Int.mul_comm]
  · simp [hi, hj]
  · simp [hi]
  · simp [hi, hj]
