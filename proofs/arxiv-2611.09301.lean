import OMAStatements.S_arxiv_2611_09301
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E hN hα hV
  refine ⟨Matrix.det_fin_zero, fun _ => ?_, fun k hk => ?_⟩
  · rw [Matrix.det_fin_one]; simp [OMA.S_arxiv_2611_09301.energyBlock]
  · set A := OMA.S_arxiv_2611_09301.energyBlock V N α E (k+2) with hA
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin k, (-1 : ℂ) ^ ((i.succ.succ : Fin (k+2)) : ℕ) * A 0 i.succ.succ *
        (A.submatrix Fin.succ (Fin.succAbove i.succ.succ)).det = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have : A 0 i.succ.succ = 0 := by
        simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Fin.val_succ, Fin.val_zero]
        split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega)
      simp [this]
    rw [hrest, add_zero]
    have h1 : A.submatrix Fin.succ (Fin.succAbove 0) =
        OMA.S_arxiv_2611_09301.energyBlock V N α E (k+1) := by
      ext i j
      simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Matrix.submatrix_apply, Fin.succAbove_zero,
        Fin.val_succ]
      split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega) | skip
      rw [show k + 2 - 1 - (i.val + 1) = k + 1 - 1 - i.val by omega]
    have h3 : (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) =
        OMA.S_arxiv_2611_09301.energyBlock V N α E k := by
      ext i j
      simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Matrix.submatrix_apply, Function.comp,
        Fin.val_succ]
      split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega) | skip
      rw [show k + 2 - 1 - (i.val + 1 + 1) = k - 1 - i.val by omega]
    have h2 : (A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
        -(α : ℂ) * (OMA.S_arxiv_2611_09301.energyBlock V N α E k).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∑ i : Fin k, (-1 : ℂ) ^ ((i.succ : Fin (k+1)) : ℕ) *
          A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 *
          ((A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
            (Fin.succAbove i.succ) Fin.succ).det = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have : A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 = 0 := by
          simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Matrix.submatrix_apply, Fin.val_succ]
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
          simp only [Fin.coe_castSucc, Fin.val_zero]
          split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega)
        rw [this, mul_zero, zero_mul]
      rw [hz, add_zero]
      have h4 : (A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
          (Fin.succAbove 0) Fin.succ = A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp, Fin.succAbove_zero]
        congr 1
      rw [h4, h3]
      have h5 : A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) 0 0 = -(α : ℂ) := by
        simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Matrix.submatrix_apply, Fin.val_succ]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
        simp only [Fin.coe_castSucc, Fin.val_zero]
        split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega)
      rw [h5]
      simp
    rw [h1, h2]
    have h6 : A 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
      simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Fin.val_zero, if_true]
      congr 3
    have h7 : A 0 (Fin.succ 0) = -(α : ℂ) := by
      simp only [A, OMA.S_arxiv_2611_09301.energyBlock, Fin.val_zero, Fin.val_succ]
      split_ifs <;> first | rfl | contradiction | (exfalso; (try simp only [or_false, false_or] at *); omega)
    rw [h6, h7]
    simp
    ring
