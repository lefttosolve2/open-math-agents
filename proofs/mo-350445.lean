import OMAStatements.S_mo_350445

open OMA.S_mo_350445
open Matrix

private lemma oma_partner_det {s : ℕ} (J : Matrix (Fin s) (Fin s) ℤ) :
    (fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) J).det = 1 := by
  let U : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ := fromBlocks 1 1 0 1
  let L : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ := fromBlocks 1 0 (-1) 1
  let V : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ := fromBlocks 1 0 J 1
  have hU : U.det = 1 := by
    simp [U]
  have hL : L.det = 1 := by
    simp [L]
  have hV : V.det = 1 := by
    simp [V]
  have h : V * (U * L * U) = fromBlocks 0 1 (-1) J := by
    simp [V, U, L, fromBlocks_multiply]
  rw [← h]
  simp [det_mul, hU, hL, hV]

private lemma oma_expanded_det {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℤ) :
    (expanded A).det = (A * upperOnes s * A.transpose).det := by
  let J := upperOnes s
  let D : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ := fromBlocks 0 1 (-1) J
  let X : Matrix (Fin n) (Fin s ⊕ Fin s) ℤ := fromCols (-(A * J)) A
  let T : Matrix (Fin n ⊕ (Fin s ⊕ Fin s)) (Fin n ⊕ (Fin s ⊕ Fin s)) ℤ :=
    fromBlocks 1 X 0 1
  have hT : T.det = 1 := by
    simp [T]
  have hD : D.det = 1 := oma_partner_det J
  let C : Matrix (Fin s ⊕ Fin s) (Fin n) ℤ := fromRows (-A.transpose) 0
  have hXC : X * C = A * J * A.transpose := by
    simp [X, C, fromCols_mul_fromRows]
  have hXD : X * D = fromCols (-A) 0 := by
    simp [X, D, fromCols_mul_fromBlocks]
  have hneg : fromCols (-A) (0 : Matrix (Fin n) (Fin s) ℤ) = -fromCols A 0 := by
    ext i j
    cases j <;> simp
  have h : T * expanded A = fromBlocks (A * J * A.transpose) 0 C D := by
    change fromBlocks 1 X 0 1 * fromBlocks 0 (fromCols A 0) C D = _
    rw [fromBlocks_multiply]
    simp [hXC, hXD, hneg, -fromCols_neg]
  have hd := congrArg Matrix.det h
  simpa [det_mul, hT, det_fromBlocks_zero₁₂, hD, J] using hd

theorem OMA.solution : type_of% @OMA.S_mo_350445.main := by
  intro n m lam _ _
  dsimp only
  have h := oma_expanded_det (singleBinomial lam m)
  exact ⟨by rw [h]; rfl, h⟩
