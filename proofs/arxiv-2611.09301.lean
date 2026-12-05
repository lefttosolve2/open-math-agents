import OMAStatements.S_arxiv_2611_09301

open OMA.S_arxiv_2611_09301

namespace OMA.P_arxiv_2611_09301

theorem sub1 (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ]
  have e : k + 2 - 1 - (i.val + 1) = k + 1 - 1 - i.val := by omega
  rw [e]
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : ¬ (i.val + 1 = j.val + 1) := by omega
    rw [if_neg h, if_neg h']
    by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h2' : i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1 := by omega
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1) := by omega
      rw [if_neg h2, if_neg h2']

theorem sub2 (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).submatrix (fun i : Fin k => i.succ.succ)
      (fun i : Fin k => i.succ.succ) = energyBlock V N α E k := by
  ext i j
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ]
  have e : k + 2 - 1 - (i.val + 1 + 1) = k - 1 - i.val := by omega
  rw [e]
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : ¬ (i.val + 1 + 1 = j.val + 1 + 1) := by omega
    rw [if_neg h, if_neg h']
    by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h2' : i.val + 1 + 1 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = i.val + 1 + 1 := by omega
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (i.val + 1 + 1 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = i.val + 1 + 1) := by
        omega
      rw [if_neg h2, if_neg h2']

theorem rec (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
        (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
          (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, energyBlock V N α E (k + 2) 0 j.succ.succ = 0 := by
    intro j
    simp [energyBlock]
  have h00 : energyBlock V N α E (k + 2) 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
    simp [energyBlock]
  have h01 : energyBlock V N α E (k + 2) 0 (Fin.succ 0) = -(α : ℂ) := by
    simp [energyBlock]
  rw [Finset.sum_eq_zero (fun j _ => by rw [hz j]; simp), h00, h01]
  have hm : ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove).det
      = -(α : ℂ) * (energyBlock V N α E k).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz' : ∀ i : Fin k, ((energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succ (0 : Fin (k + 1))).succAbove) i.succ 0 = 0 := by
      intro i
      simp [energyBlock]
    rw [Finset.sum_eq_zero (fun j _ => by rw [hz' j]; simp)]
    have hs : (((energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succ (0 : Fin (k + 1))).succAbove).submatrix (Fin.succAbove 0) Fin.succ)
        = energyBlock V N α E k := by
      rw [← sub2 V N α E k]
      ext i j
      simp [Matrix.submatrix_apply]
    rw [hs]
    simp [energyBlock]
  have hm0 : ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 0)).det
      = (energyBlock V N α E (k + 1)).det := by
    rw [← sub1 V N α E k]
    congr 1
  rw [hm, hm0]
  simp
  ring

end OMA.P_arxiv_2611_09301

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨by simp, fun _ => by simp [energyBlock], fun k _ => OMA.P_arxiv_2611_09301.rec V N α E k⟩
