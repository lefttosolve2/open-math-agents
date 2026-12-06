import OMAStatements.S_mo_109175

open Matrix OMA.S_mo_109175

private theorem shiftMatrix {d : ℕ} (A B : Block d) (t : ℝ) :
    ∀ n D, scalar (Blocks d n) t - tridiag A B n D =
      tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - D) := by
  intro n D
  induction n generalizing D with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hrow : firstRow (-B) n = -firstRow B n := by
      cases n
      · simp [firstRow]
      · ext i j
        cases j <;> simp [firstRow, Matrix.neg_apply]
    simp only [tridiag, hrow, transpose_neg]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.scalar, Matrix.sub_apply, Matrix.diagonal_apply]
    · simp [Matrix.scalar, Matrix.sub_apply]
    · simp [Matrix.scalar, Matrix.sub_apply]
    · simpa [Matrix.scalar, Matrix.sub_apply, Matrix.diagonal_apply] using
        congrFun (congrFun (ih A) i) j

private theorem eliminate {d : ℕ} (A B D : Block d) (n : ℕ) :
    tridiag A B n A - (firstRow B n)ᵀ * D⁻¹ * firstRow B n =
      tridiag A B n (A - Bᵀ * D⁻¹ * B) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    let C := firstRow B n
    let T := tridiag A B n A
    let Z : Matrix (Fin d) (Blocks d n) ℝ := 0
    change fromBlocks A C Cᵀ T - (fromCols B Z)ᵀ * D⁻¹ * fromCols B Z =
      fromBlocks (A - Bᵀ * D⁻¹ * B) C Cᵀ T
    rw [transpose_fromCols, fromRows_mul, mul_fromCols]
    ext i j
    cases i <;> cases j <;> simp [Z, Matrix.sub_apply]

private theorem sweep_det {d : ℕ} (A B : Block d) :
    ∀ n D, (∀ m ≤ n, (tridiag A B m D).det ≠ 0) →
      (tridiag A B n D).det = sweep A B n D := by
  intro n
  induction n with
  | zero => intro D _; simp [tridiag, sweep, Matrix.det_isEmpty]
  | succ n ih =>
    intro D hD
    have hdet : D.det ≠ 0 := by
      have hh := hD 1 (by omega)
      simpa [tridiag, firstRow, Matrix.det_fromBlocks_zero₂₁, Matrix.det_isEmpty] using hh
    have hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hdet
    let _ := Matrix.invertibleOfIsUnitDet D hunit
    have hstep (k : ℕ) :
        (tridiag A B (k + 1) D).det =
          D.det * (tridiag A B k (A - Bᵀ * D⁻¹ * B)).det := by
      have hh := Matrix.det_fromBlocks₁₁ D (firstRow B k) (firstRow B k)ᵀ (tridiag A B k A)
      rw [invOf_eq_nonsing_inv, eliminate] at hh
      exact hh
    rw [sweep, hstep, ih]
    intro m hm
    have h := hD (m + 1) (by omega)
    rw [hstep] at h
    exact right_ne_zero_of_mul h

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  classical
  let S : Finset ℝ := (Finset.range (n + 1)).biUnion
    (fun k => (tridiag A B k A).charpoly.roots.toFinset)
  refine ⟨S, fun t ht => ?_⟩
  rw [Matrix.eval_charpoly, shiftMatrix]
  apply sweep_det
  intro k hk hzero
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  change (tridiag A B k A).charpoly.eval t = 0
  rw [Matrix.eval_charpoly, shiftMatrix]
  exact hzero
