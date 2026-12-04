import OMAStatements.S_arxiv_2611_09301
import Mathlib

/-!
Shifting both indices by one maps the block of size `m + 1` onto the block of size `m`. Expanding
the determinant of the block of size `k + 2` along its first row leaves two terms: the `(0,0)` minor
is the block of size `k + 1`, and the `(0,1)` minor, expanded along its first column, is `-α` times
the block of size `k`. This gives the three-term recurrence.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  have hshift : ∀ (m : ℕ) (i j : Fin m),
      OMA.S_arxiv_2611_09301.energyBlock V N α E (m + 1) i.succ j.succ
        = OMA.S_arxiv_2611_09301.energyBlock V N α E m i j := by
    intro m i j
    simp only [OMA.S_arxiv_2611_09301.energyBlock, Fin.val_succ, Nat.add_right_cancel_iff]
    rw [show m + 1 - 1 - ((i : ℕ) + 1) = m - 1 - (i : ℕ) by omega]
  refine ⟨Matrix.det_isEmpty, ?_, ?_⟩
  · intro _
    rw [Matrix.det_fin_one]
    simp [OMA.S_arxiv_2611_09301.energyBlock]
  · intro k _
    have ha00 : OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 0
        = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have ha01 : OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 (Fin.succ 0) = -(α : ℂ) := by
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have ha10 : OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) (Fin.succ 0) 0 = -(α : ℂ) := by
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have hzr : ∀ j : Fin k,
        OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 j.succ.succ = 0 := by
      intro j
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have hzc : ∀ j : Fin k,
        OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) j.succ.succ 0 = 0 := by
      intro j
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have hM00 : (OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ Fin.succ
        = OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 1) := by
      ext i j
      exact hshift (k + 1) i j
    have hM01 : ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
        = OMA.S_arxiv_2611_09301.energyBlock V N α E k := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ]
      rw [hshift, hshift]
    have hdet01 : ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0))).det
        = -(α : ℂ) * (OMA.S_arxiv_2611_09301.energyBlock V N α E k).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hM01]
      have hs : ∑ i : Fin k, (-1 : ℂ) ^ ((i.succ : Fin (k + 1)) : ℕ)
          * ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
            (Fin.succAbove (Fin.succ 0))) i.succ 0
          * (((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
            (Fin.succAbove (Fin.succ 0))).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Matrix.submatrix_apply, Fin.succ_succAbove_zero, hzc i, mul_zero, zero_mul]
      rw [hs, Matrix.submatrix_apply, Fin.succ_succAbove_zero, ha10, Fin.val_zero]
      ring
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succAbove_zero, hM00,
      hdet01, ha00, ha01]
    have hs : ∑ j : Fin k, (-1 : ℂ) ^ ((j.succ.succ : Fin (k + 2)) : ℕ)
        * OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 j.succ.succ
        * ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
          j.succ.succ.succAbove).det = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hzr j, mul_zero, zero_mul]
    rw [hs]
    simp only [Fin.val_zero, Fin.val_succ]
    ring
