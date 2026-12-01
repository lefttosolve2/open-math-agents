import OMAStatements.S_mo_283285
import Mathlib

open OMA.S_mo_283285

namespace MO283285Proof

def mA : Square 2 := !![0, -2; -2, 0]
def mB : Square 2 := !![-1, 1; 1, -1]
def mC : Square 2 := !![0, 1; 1, 0]
def mD : Square 2 := !![0, -1; -1, 0]

lemma tt (d u : ℝ) : TridiagonalToeplitz (!![d, u; u, d] : Square 2) :=
  ⟨d, u, u, by intro i j; fin_cases i <;> fin_cases j <;> simp⟩

lemma e0 : (finSumFinEquiv.symm (0 : Fin (2 + 2))) = Sum.inl 0 := rfl
lemma e1 : (finSumFinEquiv.symm (1 : Fin (2 + 2))) = Sum.inl 1 := rfl
lemma e2 : (finSumFinEquiv.symm (2 : Fin (2 + 2))) = Sum.inr 0 := rfl
lemma e3 : (finSumFinEquiv.symm (3 : Fin (2 + 2))) = Sum.inr 1 := rfl

lemma s12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
lemma s22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
lemma s32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl

lemma blockC (x : ℝ) : detAt (block mA mB mC) x = (x + 2) * (x - 1) * (x ^ 2 - x + 2) := by
  have h : x • (1 : Square (2 + 2)) - block mA mB mC =
      !![x, 2, 1, -1; 2, x, -1, 1; -1, 1, x, -1; 1, -1, -1, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, mA, mB, mC, Matrix.reindex_apply, Matrix.submatrix_apply, e0, e1, e2, e3]
  rw [detAt, h, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, s12, s22, s32]
  ring

lemma blockD (x : ℝ) : detAt (block mA mB mD) x = (x + 2) * (x + 1) * (x ^ 2 - 3 * x + 6) := by
  have h : x • (1 : Square (2 + 2)) - block mA mB mD =
      !![x, 2, 1, -1; 2, x, -1, 1; -1, 1, x, 1; 1, -1, 1, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, mA, mB, mD, Matrix.reindex_apply, Matrix.submatrix_apply, e0, e1, e2, e3]
  rw [detAt, h, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, s12, s22, s32]
  ring

end MO283285Proof

open MO283285Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2, mA, mB, mC, mD, 1, -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tt 0 (-2)
  · exact tt (-1) 1
  · exact tt 0 1
  · exact tt 0 (-1)
  · simp [mA, Matrix.det_fin_two]
  · simp only [Commute, SemiconjBy, mA, mB, Matrix.mul_fin_two]; norm_num
  · simp only [Commute, SemiconjBy, mA, mC, Matrix.mul_fin_two]; norm_num
  · simp only [Commute, SemiconjBy, mB, mC, Matrix.mul_fin_two]; norm_num
  · simp only [Commute, SemiconjBy, mA, mD, Matrix.mul_fin_two]; norm_num
  · simp only [Commute, SemiconjBy, mB, mD, Matrix.mul_fin_two]; norm_num
  · intro x
    simp [detAt, mC, mD, Matrix.det_fin_two, Matrix.one_fin_two]
  · refine ⟨by simp only [Set.mem_ofPred_eq, blockC]; norm_num, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, blockC] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rcases mul_eq_zero.1 h with h | h <;> linarith
    · nlinarith [sq_nonneg (x - 1 / 2)]
  · refine ⟨by simp only [Set.mem_ofPred_eq, blockD]; norm_num, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, blockD] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rcases mul_eq_zero.1 h with h | h <;> linarith
    · nlinarith [sq_nonneg (x - 3 / 2)]
  · norm_num
