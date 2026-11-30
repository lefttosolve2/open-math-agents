import OMAStatements.S_mo_327503

open OMA.S_mo_327503

private theorem paired_mul {r s t : Type*} [Fintype s]
    (M : Matrix r s ℂ) (N : Matrix s t ℂ) :
    paired M * paired N = paired (M * N) := by
  simp [paired, Matrix.fromBlocks_multiply]

private theorem paired_one {r : Type*} [DecidableEq r] :
    paired (1 : Matrix r r ℂ) = 1 := by
  simp [paired, Matrix.map_one, Matrix.fromBlocks_one]

private theorem paired_jordan {m : ℕ} (lengths : Fin m → ℕ) (ev : Fin m → ℂ) :
    paired (jordan lengths ev) =
      Matrix.fromBlocks (jordan lengths ev) 0 0 (jordan lengths (fun i => star (ev i))) := by
  have h : (jordan lengths ev).map (starRingEnd ℂ) =
      jordan lengths (fun i => star (ev i)) := by
    ext p q
    simp only [Matrix.map_apply, jordan]
    split_ifs <;> simp
  simp only [paired, h]

theorem OMA.solution : type_of% @OMA.S_mo_327503.main := by
  intro n m sizes lengths ev A V W hVW hWV hA
  dsimp only
  rw [← paired_jordan]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, paired_mul, hVW, paired_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, paired_mul, hWV, paired_one, Matrix.submatrix_one_equiv]
  · let e := regroup sizes
    let r := Equiv.refl (BlockIndex lengths ⊕ BlockIndex lengths)
    change (paired A).submatrix e e =
      (paired V).submatrix e r * (paired (jordan lengths ev)).submatrix r r *
        (paired W).submatrix r e
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, paired_mul, paired_mul, ← hA]
