import OMAStatements.S_mo_509120
import Mathlib

namespace OMA.P_mo_509120

noncomputable def N0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 2/3, -1/3; 0, 0, 0, -1/3, 2/3; 0, 0, 0, 1/3, 1/3; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

end OMA.P_mo_509120

open OMA.P_mo_509120 in
theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  have e1 : M * N0 * M = M := by
    subst hM; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N0, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have e2 : N0 * M * N0 = N0 := by
    subst hM; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N0, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have e3 : (M * N0).transpose = M * N0 := by
    subst hM; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N0, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have e4 : (N0 * M).transpose = N0 * M := by
    subst hM; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N0, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  -- uniqueness of the Moore-Penrose inverse
  have hMt1 : M.transpose = M.transpose * M * N0 := by
    calc M.transpose = (M * N0 * M).transpose := by rw [e1]
      _ = M.transpose * (M * N0).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M.transpose * M * N0 := by rw [e3, Matrix.mul_assoc]
  have hMt2 : M.transpose = N * M * M.transpose := by
    calc M.transpose = (M * N * M).transpose := by rw [h1]
      _ = (N * M).transpose * M.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N * M * M.transpose := by rw [h4]
  have hN : N = N * M * N0 := by
    calc N = N * M * N := h2.symm
      _ = N * (M * N).transpose := by rw [h3, Matrix.mul_assoc]
      _ = N * N.transpose * M.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N * N.transpose * (M.transpose * M * N0) := by rw [← hMt1]
      _ = N * (M * N).transpose * M * N0 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N * M * N * M * N0 := by rw [h3]; simp only [Matrix.mul_assoc]
      _ = N * M * N0 := by rw [h2]
  have hN0 : N0 = N * M * N0 := by
    calc N0 = N0 * M * N0 := e2.symm
      _ = (N0 * M).transpose * N0 := by rw [e4]
      _ = M.transpose * N0.transpose * N0 := by simp only [Matrix.transpose_mul]
      _ = (N * M * M.transpose) * N0.transpose * N0 := by rw [← hMt2]
      _ = N * M * (N0 * M).transpose * N0 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N * M * N0 * M * N0 := by rw [e4]; simp only [Matrix.mul_assoc]
      _ = N * M * N0 := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc N0 M N0, e2]
  have hNN : N = N0 := hN.trans hN0.symm
  subst hNN
  have hs : ∑ i, ∑ j, N0 i j = 4 / 3 := by
    simp [N0, Fin.sum_univ_five]; norm_num
  refine ⟨hs, ?_⟩
  rintro ⟨k, hk⟩
  rw [hs] at hk
  have h1' : (1 : ℝ) < k := by linarith
  have h2' : (k : ℝ) < 2 := by linarith
  have a1 : (1 : ℤ) < k := by exact_mod_cast h1'
  have a2 : k < 2 := by exact_mod_cast h2'
  omega
