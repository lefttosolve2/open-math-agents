import OMAStatements.S_mo_235344

open Matrix OMA.S_mo_235344

private def L : Matrix (Fin 6) (Fin 6) ℚ :=
  (3⁻¹ : ℚ) • !![-4, -1, 5, 1, 1, 1; 5, 2, -7, 1, 1, 1; -1, -1, 2, 1, 1, 1;
    1, 1, 1, -1, -1, 2; 1, 1, 1, 2, -1, -1; 1, 1, 1, -1, 2, -1]

private def R : Matrix (Fin 6) (Fin 6) ℚ :=
  (3⁻¹ : ℚ) • !![-4, -1, 5, 1, 1, 1; 5, 2, -7, 1, 1, 1; -1, -1, 2, 1, 1, 1;
    1, 1, 1, -1, 2, -1; 1, 1, 1, -1, -1, 2; 1, 1, 1, 2, -1, -1]

private def edet : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n + 1, M => (List.ofFn fun j : Fin (n + 1) =>
      (-1) ^ (j : ℕ) * M 0 j * edet (M.submatrix Fin.succ j.succAbove)).sum

private lemma edet_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : edet M = M.det := by
  induction n with
  | zero => simp [edet]
  | succ n ih => rw [Matrix.det_succ_row_zero]; simp only [edet, List.sum_ofFn, ih]

private def lmat (M : Matrix (Fin 6) (Fin 6) ℚ) (l : List (Fin 6)) :
    Matrix (Fin l.length) (Fin l.length) ℚ := fun i j => M l[i.1] l[j.1]

private lemma mminors : ∀ f : Fin 6 → Bool,
    edet (lmat L ((List.finRange 6).filter f)) = edet (lmat R ((List.finRange 6).filter f)) := by
  decide +kernel

private lemma lr_mul : L * R = 1 := by decide +kernel
private lemma l_nz (i j : Fin 6) : L i j ≠ 0 := by fin_cases i <;> fin_cases j <;> decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235344.main) := by
  intro h
  let A := L.map (Rat.castHom ℝ)
  let B := R.map (Rat.castHom ℝ)
  have hab : A * B = 1 := by
    rw [← Matrix.map_mul, lr_mul]; ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hab
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 =>
    zero_ne_one (by rw [← zero_mul B.det, ← h0, ← Matrix.det_mul, hab, Matrix.det_one])
  have hirr : IrreducibleSupport A := fun s ⟨i, hi⟩ hs => by
    have ⟨j, hj⟩ : ∃ j, j ∉ s := by by_contra! hall; exact hs (Finset.eq_univ_of_forall hall)
    exact ⟨i, hi, j, hj, by simpa [A] using l_nz i j⟩
  have hp (s : Finset (Fin 6)) : principalMinor A s = principalMinor A⁻¹ s := by
    rw [hinv]; unfold principalMinor
    have hs : (List.finRange 6).filter (fun i => decide (i ∈ s)) = s.sort (· ≤ ·) :=
      (((List.sortedLT_finRange 6).pairwise.filter _).sortedLT).eq_of_mem_iff s.sortedLT_sort (by simp)
    have hm := mminors (fun i => decide (i ∈ s))
    rw [hs, edet_eq, edet_eq] at hm
    let e : Fin s.card ≃ Fin (s.sort (· ≤ ·)).length := finCongr (Finset.length_sort _).symm
    have he (M : Matrix (Fin 6) (Fin 6) ℚ) :
        (lmat M (s.sort (· ≤ ·))).submatrix e e = M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := by
      ext i j; simp [lmat, e, Finset.orderEmbOfFin_apply]
    have hq : (L.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det =
        (R.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det := by
      rwa [← he, ← he, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]
    change ((Rat.castHom ℝ).mapMatrix (L.submatrix _ _)).det = ((Rat.castHom ℝ).mapMatrix (R.submatrix _ _)).det
    rw [← RingHom.map_det, ← RingHom.map_det, hq]
  obtain ⟨d, hd, hsim | hsim⟩ := h 6 A hu hirr hp
  · rw [hinv] at hsim
    have h1 := congrFun (congrFun hsim 0) 3
    have h2 := congrFun (congrFun hsim 3) 4
    have h3 := congrFun (congrFun hsim 4) 0
    simp only [A, B, L, R, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 h3
    norm_num at h1 h2 h3; exact hd 0 (by linarith)
  · rw [hinv] at hsim
    have h1 := congrFun (congrFun hsim 0) 1
    have h2 := congrFun (congrFun hsim 1) 2
    have h3 := congrFun (congrFun hsim 2) 0
    simp only [A, B, L, R, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 h3
    norm_num at h1 h2 h3; exact hd 0 (by linarith)
