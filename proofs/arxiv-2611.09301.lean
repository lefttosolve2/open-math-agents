import OMAStatements.S_arxiv_2611_09301

-- Problem: arxiv-2611.09301
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E hN hα hV
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.det_isEmpty
  · intro _
    rw [Matrix.det_unique]
    simp [OMA.S_arxiv_2611_09301.energyBlock]
  · intro k hk
    set M := OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) with hM
    have hval : ∀ i j : Fin (k + 2), M i j =
        if i.val = j.val then E - V (((k + 2 - 1 - i.val : ℕ) : ℝ) / (N : ℝ))
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(α : ℂ) else 0 := fun i j => rfl
    have hA : M.submatrix Fin.succ Fin.succ = OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 1) := by
      ext i j
      rw [Matrix.submatrix_apply, hval]
      simp only [OMA.S_arxiv_2611_09301.energyBlock, Fin.val_succ]
      have c1 : (i.val + 1 = j.val + 1) ↔ (i.val = j.val) := by omega
      have c2 : (i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1) ↔
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      have c3 : k + 2 - 1 - (i.val + 1) = k + 1 - 1 - i.val := by omega
      simp only [c1, c2, c3]
    have hB : M.submatrix (fun i : Fin k => i.succ.succ) (fun j : Fin k => j.succ.succ) =
        OMA.S_arxiv_2611_09301.energyBlock V N α E k := by
      ext i j
      rw [Matrix.submatrix_apply, hval]
      simp only [OMA.S_arxiv_2611_09301.energyBlock, Fin.val_succ]
      have c1 : (i.val + 1 + 1 = j.val + 1 + 1) ↔ (i.val = j.val) := by omega
      have c2 : (i.val + 1 + 1 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = i.val + 1 + 1) ↔
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      have c3 : k + 2 - 1 - (i.val + 1 + 1) = k - 1 - i.val := by omega
      simp only [c1, c2, c3]
    have h00 : M 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
      rw [hval, if_pos rfl]
      rfl
    have h01 : M 0 1 = -(α : ℂ) := by
      rw [hval, if_neg (by simp), if_pos (by simp)]
    have h10 : M 1 0 = -(α : ℂ) := by
      rw [hval, if_neg (by simp), if_pos (by simp)]
    have h0r : ∀ j : Fin k, M 0 j.succ.succ = 0 := by
      intro j
      rw [hval, if_neg (by simp only [Fin.val_zero, Fin.val_succ]; omega),
        if_neg (by simp only [Fin.val_zero, Fin.val_succ]; omega)]
    have hr0 : ∀ i : Fin k, M i.succ.succ 0 = 0 := by
      intro i
      rw [hval, if_neg (by simp only [Fin.val_zero, Fin.val_succ]; omega),
        if_neg (by simp only [Fin.val_zero, Fin.val_succ]; omega)]
    have hdet : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
        M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have ht : ∀ x : Fin k, (-1 : ℂ) ^ (x.succ.succ : ℕ) * M 0 x.succ.succ *
          (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
        intro x
        rw [h0r x]
        ring
      simp only [ht, Finset.sum_const_zero, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, Fin.succAbove_zero]
      ring
    have hdet' : (M.submatrix Fin.succ (Fin.succAbove 1)).det =
        M 1 0 * (M.submatrix (fun i : Fin k => i.succ.succ) (fun j : Fin k => j.succ.succ)).det := by
      have hsub : (M.submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ =
          M.submatrix (fun i : Fin k => i.succ.succ) (fun j : Fin k => j.succ.succ) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.one_succAbove_succ]
      have h10' : (M.submatrix Fin.succ (Fin.succAbove 1)) 0 0 = M 1 0 := by
        simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.one_succAbove_zero]
      have ht : ∀ x : Fin k, (-1 : ℂ) ^ (x.succ : ℕ) *
          (M.submatrix Fin.succ (Fin.succAbove 1)) x.succ 0 *
          ((M.submatrix Fin.succ (Fin.succAbove 1)).submatrix x.succ.succAbove Fin.succ).det = 0 := by
        intro x
        have h0 : (M.submatrix Fin.succ (Fin.succAbove 1)) x.succ 0 = 0 := by
          rw [Matrix.submatrix_apply, Fin.one_succAbove_zero]
          exact hr0 x
        rw [h0]
        ring
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [ht, Finset.sum_const_zero]
      rw [hsub, h10']
      simp
    rw [hdet, hdet', hA, hB, h00, h01, h10]
    ring
