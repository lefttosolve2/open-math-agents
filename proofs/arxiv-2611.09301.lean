import OMAStatements.S_arxiv_2611_09301

namespace OMA.S_arxiv_2611_09301

variable (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ)

theorem energyBlock_submatrix_succ (n : ℕ) :
    (energyBlock V N α E (n + 1)).submatrix Fin.succ Fin.succ = energyBlock V N α E n := by
  ext i j
  have hdiag : n + 1 - 1 - (i.val + 1) = n - 1 - i.val := by omega
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ, hdiag,
    Nat.add_right_cancel_iff]

theorem energyBlock_det_recurrence (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
      (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
        (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  let A := energyBlock V N α E (k + 2)
  let B := A.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove
  have hfirst : A 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
    simp [A, energyBlock]
  have hsecond : A 0 (Fin.succ 0) = -(α : ℂ) := by
    simp [A, energyBlock]
  have hrow (j : Fin k) : A 0 j.succ.succ = 0 := by
    simp [A, energyBlock, Fin.val_succ]
  have htrailing : A.submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) :=
    energyBlock_submatrix_succ V N α E (k + 1)
  have hskip_succ : (Fin.succ (0 : Fin (k + 1))).succAbove ∘ Fin.succ =
      Fin.succ ∘ (Fin.succ : Fin k → Fin (k + 1)) := by
    funext j
    exact Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos j)
  have hcolumn_first : B 0 0 = -(α : ℂ) := by
    simp [B, A, energyBlock]
  have hcolumn (i : Fin k) : B i.succ 0 = 0 := by
    simp [B, A, energyBlock, Fin.val_succ]
  have hminor : B.submatrix Fin.succ Fin.succ = energyBlock V N α E k := by
    change (A.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove).submatrix
      Fin.succ Fin.succ = _
    rw [Matrix.submatrix_submatrix, hskip_succ, ← Matrix.submatrix_submatrix,
      htrailing, energyBlock_submatrix_succ]
  have hdetB : B.det = -(α : ℂ) * (energyBlock V N α E k).det := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hcolumn_first,
      hcolumn, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hminor]
  change A.det = _
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ,
    zero_add, pow_one, hfirst, hsecond, hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change _ * (A.submatrix Fin.succ Fin.succ).det + (-1 : ℂ) * -(α : ℂ) * B.det = _
  rw [htrailing, hdetB]
  ring

end OMA.S_arxiv_2611_09301

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨Matrix.det_fin_zero, ?_, ?_⟩
  · intro _
    rw [Matrix.det_fin_one]
    simp [OMA.S_arxiv_2611_09301.energyBlock]
  · intro k _
    exact OMA.S_arxiv_2611_09301.energyBlock_det_recurrence V N α E k
