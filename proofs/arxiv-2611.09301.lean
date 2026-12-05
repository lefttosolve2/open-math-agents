import OMAStatements.S_arxiv_2611_09301
import Mathlib

open OMA.S_arxiv_2611_09301

lemma OMA.eb_succ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) (i j : Fin k) :
    energyBlock V N α E (k + 1) i.succ j.succ = energyBlock V N α E k i j := by
  simp only [energyBlock, Fin.val_succ]
  have h : k + 1 - 1 - (i.val + 1) = k - 1 - i.val := by omega
  rw [h]
  simp only [Nat.add_right_cancel_iff]

lemma OMA.eb_zero_succ_succ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) (j : Fin k) :
    energyBlock V N α E (k + 2) 0 j.succ.succ = 0 := by
  simp [energyBlock]

lemma OMA.eb_succ_succ_zero (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) (j : Fin k) :
    energyBlock V N α E (k + 2) j.succ.succ 0 = 0 := by
  simp [energyBlock]

lemma OMA.eb_key (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
        (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
          (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  have h1 : (energyBlock V N α E (k + 2)).submatrix Fin.succ Fin.succ
      = energyBlock V N α E (k + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, OMA.eb_succ]
  have h2 : ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      Fin.succ Fin.succ = energyBlock V N α E k := by
    ext i j
    have hs : Fin.succAbove (1 : Fin (k + 2)) j.succ = j.succ.succ := by
      ext
      simp [Fin.succAbove, Fin.lt_def]
    simp only [Matrix.submatrix_apply, hs, OMA.eb_succ]
  have h00 : energyBlock V N α E (k + 2) 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
    simp [energyBlock]
  have h01 : energyBlock V N α E (k + 2) 0 1 = -(α : ℂ) := by
    simp [energyBlock]
  have h10 : energyBlock V N α E (k + 2) (Fin.succ 0) 0 = -(α : ℂ) := by
    simp [energyBlock]
  have hB : ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det
      = -(α : ℂ) * (energyBlock V N α E k).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : Fin.succAbove (1 : Fin (k + 2)) 0 = 0 := by
      ext
      simp [Fin.succAbove]
    simp only [Matrix.submatrix_apply, hz, OMA.eb_succ_succ_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.succAbove_zero, h2, h10, Fin.val_zero, pow_zero,
      one_mul]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [OMA.eb_zero_succ_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.succAbove_zero, h1, h00, Fin.val_zero, pow_zero, one_mul]
  have e1 : (Fin.succ (0 : Fin (k + 1))) = (1 : Fin (k + 2)) := rfl
  rw [e1, hB, h01]
  simp only [Fin.val_one, pow_one]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro _
    simp [energyBlock]
  · intro k _
    exact OMA.eb_key V N α E k
