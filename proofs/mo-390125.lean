import OMAStatements.S_mo_390125

open Matrix

private lemma det_lowerTri {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    L.det = ∏ i : Fin n, L i i := by
  have hbt : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hL i j hij
  exact Matrix.det_of_isLowerTriangular L hbt

private lemma det_upperTri {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : ∀ i j : Fin n, j < i → U i j = 0) :
    U.det = ∏ i : Fin n, U i i := by
  have hbt : U.BlockTriangular id := by
    intro i j hij
    exact hU i j hij
  exact Matrix.det_of_isUpperTriangular hbt

private lemma submatrix_mul_lu {n k : ℕ} (hk : k ≤ n)
    (L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    (L * U).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        U.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsplit : ∑ x : Fin n, L (Fin.castLE hk i) x * U x (Fin.castLE hk j) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val < k),
        L (Fin.castLE hk i) x * U x (Fin.castLE hk j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    have hnot : ¬ x.val < k := by simpa using hx
    have hlt : Fin.castLE hk i < x := by change i.val < x.val; omega
    rw [hL _ _ hlt, zero_mul]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun x _ => Fin.castLE hk x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    simp [Fin.castLE]
  · intro x₁ _ x₂ _ h
    exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h)
  · intro x hx
    have hxk : x.val < k := by simpa using hx
    exact ⟨⟨x.val, hxk⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma lu_iff_aux : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.det ≠ 0 →
    ((∃ L U : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j : Fin n, i < j → L i j = 0) ∧
        L.det ≠ 0 ∧
        (∀ i j : Fin n, j < i → U i j = 0) ∧
        (∀ i : Fin n, U i i = 1) ∧
        B = L * U) ↔
      ∀ (k : ℕ) (hk : k < n),
        (B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro B _
    constructor
    · intro _ k hk; omega
    · intro _
      exact ⟨1, 1, fun i => i.elim0, by simp, fun i => i.elim0, fun i => i.elim0, by
        ext i; exact i.elim0⟩
  | succ m ih =>
    intro B hBdet
    constructor
    · rintro ⟨L, U, hL, hLdet, hU, hU1, rfl⟩ k hk
      rw [det_lowerTri L hL] at hLdet
      have hLdiag : ∀ i : Fin (m + 1), L i i ≠ 0 := by
        intro i hi
        exact hLdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      rw [submatrix_mul_lu hk.le L U hL, Matrix.det_mul]
      have hLk : (L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
        rw [det_lowerTri (L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)) (fun i j hij => hL _ _ hij)]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hLdiag (Fin.castLE hk.le i)
      have hUk : (U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 := by
        rw [det_upperTri (U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)) (fun i j hji => hU _ _ hji)]
        exact Finset.prod_eq_one fun i _ => hU1 (Fin.castLE hk.le i)
      rw [hUk, mul_one]
      exact hLk
    · intro hminors
      have hB00 : B 0 0 ≠ 0 := by
        by_cases hm0 : m = 0
        · subst hm0
          simpa using hBdet
        · have h1 := hminors 1 (by omega)
          have hdet1 : (B.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.zero_le m)))
              (Fin.castLE (Nat.succ_le_succ (Nat.zero_le m)))).det = B 0 0 := by
            simp
          rwa [hdet1] at h1
      let S : Matrix (Fin m) (Fin m) ℝ :=
        fun i j => B i.succ j.succ - (B i.succ 0 / B 0 0) * B 0 j.succ
      have hminor_eq : ∀ (k : ℕ) (hk : k ≤ m),
          (B.submatrix (Fin.castLE (Nat.succ_le_succ hk))
            (Fin.castLE (Nat.succ_le_succ hk))).det =
          B 0 0 * (S.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
        intro k hk
        let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
          fun i j => if i = j then 1 else if j = 0 then B (Fin.castLE (Nat.succ_le_succ hk) i) 0 / B 0 0 else 0
        let W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
          Fin.cases
            (fun j => B 0 (Fin.castLE (Nat.succ_le_succ hk) j))
            (fun i => Fin.cases 0 (fun j => S (Fin.castLE hk i) (Fin.castLE hk j)))
        have hEW : B.submatrix (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)) = E * W := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          rw [Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [E, W, Fin.cases_zero, ↓reduceIte, one_mul]
            have h0 : ∑ x : Fin k, (if (0 : Fin (k + 1)) = x.succ then (1 : ℝ) else
                if x.succ = 0 then B (Fin.castLE (Nat.succ_le_succ hk) 0) 0 / B 0 0 else 0) *
                W x.succ j = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [Fin.succ_ne_zero, (Fin.succ_ne_zero x).symm]
            rw [h0, add_zero]
            rfl
          · simp only [E, W, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
            have hsum : ∑ x : Fin k, (if i'.succ = x.succ then (1 : ℝ) else 0) *
                (Fin.cases (0 : ℝ) (fun j' => S (Fin.castLE hk x) (Fin.castLE hk j')) j) =
                Fin.cases (0 : ℝ) (fun j' => S (Fin.castLE hk i') (Fin.castLE hk j')) j := by
              rw [Finset.sum_eq_single i']
              · simp
              · intro x _ hxi
                simp [Fin.succ_inj, hxi.symm]
              · intro h; exact absurd (Finset.mem_univ i') h
            rw [hsum]
            cases j using Fin.cases with
            | zero =>
              change B (Fin.castLE (Nat.succ_le_succ hk) i'.succ) 0 =
                B (Fin.castLE (Nat.succ_le_succ hk) i'.succ) 0 / B 0 0 * B 0 0 + 0
              rw [add_zero, div_mul_cancel₀ _ hB00]
            | succ j' =>
              change B (Fin.castLE (Nat.succ_le_succ hk) i'.succ) (Fin.castLE (Nat.succ_le_succ hk) j'.succ) =
                B (Fin.castLE (Nat.succ_le_succ hk) i'.succ) 0 / B 0 0 *
                  B 0 (Fin.castLE (Nat.succ_le_succ hk) j'.succ) + S (Fin.castLE hk i') (Fin.castLE hk j')
              have hi_eq : Fin.castLE (Nat.succ_le_succ hk) i'.succ = (Fin.castLE hk i').succ := rfl
              have hj_eq : Fin.castLE (Nat.succ_le_succ hk) j'.succ = (Fin.castLE hk j').succ := rfl
              rw [hi_eq, hj_eq]
              dsimp only [S]
              ring
        have hEdet : E.det = 1 := by
          rw [det_lowerTri E]
          · simp [E]
          · intro i j hij
            have hne : i ≠ j := ne_of_lt hij
            have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
            simp [E, hne, hj0]
        have hWdet : W.det = B 0 0 * (S.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
          rw [Matrix.det_succ_column_zero]
          rw [Fin.sum_univ_succ]
          have hrest : ∑ x : Fin k, (-1 : ℝ) ^ (x.succ : ℕ) * W x.succ 0 *
              (W.submatrix x.succ.succAbove Fin.succ).det = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [W]
          rw [hrest, add_zero]
          simp only [W, Fin.val_zero, pow_zero, one_mul, Fin.cases_zero]
          congr 1
        rw [hEW, Matrix.det_mul, hEdet, one_mul, hWdet]
      have hSdet : S.det ≠ 0 := by
        have hfull := hminor_eq m le_rfl
        have hBeq : B.submatrix (Fin.castLE (Nat.succ_le_succ le_rfl))
            (Fin.castLE (Nat.succ_le_succ le_rfl)) = B := by ext i j; rfl
        have hSeq : S.submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl) = S := by ext i j; rfl
        rw [hBeq, hSeq] at hfull
        intro h0
        rw [h0, mul_zero] at hfull
        exact hBdet hfull
      have hSminors : ∀ (k : ℕ) (hk : k < m),
          (S.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
        intro k hk
        have hm := hminor_eq k hk.le
        have hBk := hminors (k + 1) (Nat.succ_lt_succ hk)
        intro h0
        rw [h0, mul_zero] at hm
        exact hBk hm
      obtain ⟨L₁, U₁, hL₁, hL₁det, hU₁, hU₁1, hSLU⟩ := (ih S hSdet).mpr hSminors
      let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Fin.cases
          (Fin.cases (B 0 0) (fun _ => 0))
          (fun i => Fin.cases (B i.succ 0) (fun j => L₁ i j))
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Fin.cases
          (Fin.cases 1 (fun j => B 0 j.succ / B 0 0))
          (fun i => Fin.cases 0 (fun j => U₁ i j))
      refine ⟨L, U, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => simp [L]
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
          | succ j' =>
            simp only [L, Fin.cases_succ]
            exact hL₁ i' j' (Fin.succ_lt_succ_iff.mp hij)
      · rw [det_lowerTri L (by
          intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j' => simp [L]
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
            | succ j' =>
              simp only [L, Fin.cases_succ]
              exact hL₁ i' j' (Fin.succ_lt_succ_iff.mp hij))]
        rw [Fin.prod_univ_succ]
        simp only [L, Fin.cases_zero, Fin.cases_succ]
        rw [← det_lowerTri L₁ hL₁]
        exact mul_ne_zero hB00 hL₁det
      · intro i j hji
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hji (lt_irrefl _)
          | succ j' => exact absurd hji (not_lt.mpr (Fin.zero_le _))
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [U]
          | succ j' =>
            simp only [U, Fin.cases_succ]
            exact hU₁ i' j' (Fin.succ_lt_succ_iff.mp hji)
      · intro i
        refine Fin.cases (by simp [U]) (fun i' => by simp [U, hU₁1 i']) i
      · ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [L, U]
        · simp only [L, U, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
          exact (mul_div_cancel₀ _ hB00).symm
        · simp [L, U]
        · simp only [L, U, Fin.cases_zero, Fin.cases_succ]
          have hLU : ∑ x : Fin m, L₁ i' x * U₁ x j' = S i' j' := by
            have := congrFun (congrFun hSLU i') j'
            simpa [Matrix.mul_apply] using this.symm
          rw [hLU]
          dsimp only [S]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_390125.main := by
  intro n A σ hA
  have hBdet : (A.submatrix σ id).det ≠ 0 := by
    rw [Matrix.det_permute]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) hA
  exact lu_iff_aux n (A.submatrix σ id) hBdet
