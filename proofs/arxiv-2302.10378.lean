import OMAStatements.S_arxiv_2302_10378
import Mathlib

open Matrix OMA.S_arxiv_2302_10378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378.main := by
  refine ⟨fun z => ⟨?_, ?_, ?_, ?_⟩, fun z => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M24]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M24] <;>
      first
        | exact ⟨0, by simp⟩ | exact ⟨1, by simp⟩
        | (right; exact ⟨0, by simp⟩) | (right; exact ⟨1, by simp⟩)
  · simp [M24, Matrix.det_fin_two]; ring
  · intro hz hd
    simp [M24, Matrix.det_fin_two] at hd
    apply hz
    have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    funext i; fin_cases i <;> simp [h0, h1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M37]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M37] <;>
      first
        | exact ⟨0, by simp⟩ | exact ⟨1, by simp⟩ | exact ⟨2, by simp⟩
        | (right; exact ⟨0, by simp⟩) | (right; exact ⟨1, by simp⟩)
        | (right; exact ⟨2, by simp⟩)
  · simp [M37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, show Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 3) (0 : Fin 2) = (1 : Fin 3) from rfl, show Fin.succAbove (0 : Fin 3) (1 : Fin 2) = (2 : Fin 3) from rfl, show Fin.succAbove (1 : Fin 3) (0 : Fin 2) = (0 : Fin 3) from rfl, show Fin.succAbove (1 : Fin 3) (1 : Fin 2) = (2 : Fin 3) from rfl, show Fin.succAbove (2 : Fin 3) (0 : Fin 2) = (0 : Fin 3) from rfl, show Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) from rfl, show Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) from rfl, show Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) from rfl]; ring
  · intro hz hd
    have hdet : (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 := by
      simp [M37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, show Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) from rfl, show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) from rfl, show Fin.succAbove (0 : Fin 3) (0 : Fin 2) = (1 : Fin 3) from rfl, show Fin.succAbove (0 : Fin 3) (1 : Fin 2) = (2 : Fin 3) from rfl, show Fin.succAbove (1 : Fin 3) (0 : Fin 2) = (0 : Fin 3) from rfl, show Fin.succAbove (1 : Fin 3) (1 : Fin 2) = (2 : Fin 3) from rfl, show Fin.succAbove (2 : Fin 3) (0 : Fin 2) = (0 : Fin 3) from rfl, show Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) from rfl, show Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) from rfl, show Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) from rfl]; ring
    rw [hdet] at hd
    apply hz
    have ha : 0 ≤ (z 0 ^ 2 + z 1 ^ 2) ^ 2 := sq_nonneg _
    have hb : 0 ≤ z 2 ^ 4 := by positivity
    have h01 : z 0 ^ 2 + z 1 ^ 2 = 0 := by
      have : (z 0 ^ 2 + z 1 ^ 2) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have h2 : z 2 = 0 := by
      have : z 2 ^ 4 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · intro s x
    simp [g, M37, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
