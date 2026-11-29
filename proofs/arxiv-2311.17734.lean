import OMAStatements.S_arxiv_2311_17734

open Matrix

private theorem weighing (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, Q i j = 0 ∨ Q i j = 1 ∨ Q i j = -1) ∧
      Qᵀ * Q = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      Q * Qᵀ = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  induction k with
  | zero => exact ⟨1, by decide, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, Q, hQ, hL, hR⟩ := ih
    let T := fromBlocks Q 1 (-1) Qᵀ
    have htranspose : Tᵀ = fromBlocks Qᵀ (-1) 1 Q := by
      simp [T, fromBlocks_transpose]
    have hd : (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + 1 =
        (↑(k + 1) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [Nat.cast_succ, add_smul, one_smul]
    have hblock : fromBlocks
        ((↑(k + 1) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) 0 0
        ((↑(k + 1) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
        (↑(k + 1) : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp
    have hTL : Tᵀ * T = (↑(k + 1) : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) _ ℤ) := by
      rw [htranspose]
      change fromBlocks Qᵀ (-1) 1 Q * fromBlocks Q 1 (-1) Qᵀ = _
      rw [Matrix.fromBlocks_multiply]
      simpa [hL, hR, hd, add_comm] using hblock
    have hTR : T * Tᵀ = (↑(k + 1) : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) _ ℤ) := by
      rw [htranspose]
      change fromBlocks Q 1 (-1) Qᵀ * fromBlocks Qᵀ (-1) 1 Q = _
      rw [Matrix.fromBlocks_multiply]
      simpa [hL, hR, hd, add_comm] using hblock
    have hT (i j : Fin n ⊕ Fin n) : T i j = 0 ∨ T i j = 1 ∨ T i j = -1 := by
      rcases i with i | i <;> rcases j with j | j
      · exact hQ i j
      · change (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ _ ∨ _
        by_cases h : i = j <;> simp [T, Matrix.one_apply, h]
      · change (-1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ _ ∨ _
        by_cases h : i = j <;> simp [T, h]
      · exact hQ j i
    let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
    let R := T.submatrix e.symm e.symm
    refine ⟨n + n, by omega, R, fun i j => hT (e.symm i) (e.symm j), ?_, ?_⟩
    · rw [show Rᵀ = Tᵀ.submatrix e.symm e.symm from rfl, Matrix.submatrix_mul_equiv]
      rw [hTL]
      change (↑(k + 1) : ℤ) • ((1 : Matrix (Fin n ⊕ Fin n) _ ℤ).submatrix e.symm e.symm) = _
      rw [Matrix.submatrix_one_equiv]
    · rw [show Rᵀ = Tᵀ.submatrix e.symm e.symm from rfl, Matrix.submatrix_mul_equiv]
      rw [hTR]
      change (↑(k + 1) : ℤ) • ((1 : Matrix (Fin n ⊕ Fin n) _ ℤ).submatrix e.symm e.symm) = _
      rw [Matrix.submatrix_one_equiv]

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro k _
  obtain ⟨n, hn, Q, hQ, hL, _⟩ := weighing k
  exact ⟨n, hn, Q, hQ, hL⟩
