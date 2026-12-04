import OMAStatements.S_arxiv_2611_09301
import Mathlib

open OMA.S_arxiv_2611_09301 Matrix

theorem minor00 (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) := by
  ext i j
  simp only [submatrix_apply, energyBlock, Fin.val_succ]
  by_cases h : i.val = j.val
  · have hij : (i.val + 1 = j.val + 1) := by omega
    rw [if_pos hij, if_pos h]
    congr 4
    omega
  · have hij : ¬ (i.val + 1 = j.val + 1) := by omega
    have h2 : (i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
    simp only [hij, h, if_false, h2]

theorem minor11 (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      Fin.succ Fin.succ = energyBlock V N α E k := by
  ext i j
  have hs : ∀ j : Fin k, (Fin.succAbove (1 : Fin (k + 2)) j.succ) = j.succ.succ := by
    intro j
    apply Fin.ext
    simp [Fin.succAbove, Fin.lt_def]
  simp only [submatrix_apply, hs, energyBlock, Fin.val_succ]
  by_cases h : i.val = j.val
  · have hij : (i.val + 1 + 1 = j.val + 1 + 1) := by omega
    rw [if_pos hij, if_pos h]
    congr 4
    omega
  · have hij : ¬ (i.val + 1 + 1 = j.val + 1 + 1) := by omega
    have h2 : (i.val + 1 + 1 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = i.val + 1 + 1) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
    simp only [hij, h, if_false, h2]

theorem rec_det (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
      (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
        (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin k, (-1 : ℂ) ^ (j.succ.succ : ℕ) *
      energyBlock V N α E (k + 2) 0 j.succ.succ *
      ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove j.succ.succ)).det = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have : energyBlock V N α E (k + 2) 0 j.succ.succ = 0 := by
      simp only [energyBlock, Fin.val_succ, Fin.val_zero]
      have h1 : ¬ (0 = j.val + 1 + 1) := by omega
      have h2 : ¬ (0 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = 0) := by omega
      simp only [h1, h2, if_false]
    rw [this]; ring
  rw [hrest, add_zero]
  have h00 : energyBlock V N α E (k + 2) 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
    simp only [energyBlock, Fin.val_zero, if_true]
    congr 3
  have h01 : energyBlock V N α E (k + 2) 0 (Fin.succ 0) = -(α : ℂ) := by
    simp only [energyBlock, Fin.val_zero, Fin.val_succ]
    simp
  have hm0 : (energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove (0 : Fin (k + 2)))
      = energyBlock V N α E (k + 1) := by
    rw [Fin.succAbove_zero]
    exact minor00 V N α E k
  have hM1 : ((energyBlock V N α E (k + 2)).submatrix Fin.succ
      (Fin.succAbove (Fin.succ (0 : Fin (k + 1))))).det
      = -(α : ℂ) * (energyBlock V N α E k).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hrest2 : ∑ i : Fin k, (-1 : ℂ) ^ (i.succ : ℕ) *
        ((energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove (Fin.succ (0 : Fin (k + 1))))) i.succ 0 *
        (((energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove (Fin.succ (0 : Fin (k + 1))))).submatrix
            (Fin.succAbove i.succ) Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : ((energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove (Fin.succ (0 : Fin (k + 1))))) i.succ 0 = 0 := by
        have hz : Fin.succAbove (Fin.succ (0 : Fin (k + 1))) 0 = 0 := by
          apply Fin.ext; simp [Fin.succAbove, Fin.lt_def]
        simp only [submatrix_apply, hz, energyBlock, Fin.val_succ, Fin.val_zero]
        have h1 : ¬ (i.val + 1 + 1 = 0) := by omega
        have h2 : ¬ (i.val + 1 + 1 + 1 = 0 ∨ 0 + 1 = i.val + 1 + 1) := by omega
        simp only [h1, h2, if_false]
      rw [this]; ring
    rw [hrest2, add_zero]
    have hz : Fin.succAbove (Fin.succ (0 : Fin (k + 1))) 0 = 0 := by
      apply Fin.ext; simp [Fin.succAbove, Fin.lt_def]
    have he : ((energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ (0 : Fin (k + 1))))) 0 0 = -(α : ℂ) := by
      simp only [submatrix_apply, hz, energyBlock, Fin.val_succ, Fin.val_zero]
      simp
    rw [he, Fin.succAbove_zero]
    have h1 : (Fin.succ (0 : Fin (k + 1))) = (1 : Fin (k + 2)) := rfl
    rw [h1, minor11]
    simp
  rw [h00, h01, hm0, hM1]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨?_, ?_, ?_⟩
  · exact det_isEmpty
  · intro _
    rw [det_unique]
    simp [energyBlock]
  · intro k _
    exact rec_det V N α E k
