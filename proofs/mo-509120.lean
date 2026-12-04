import OMAStatements.S_mo_509120
import Mathlib

-- Uniqueness of the Moore-Penrose inverse (real case), by the standard transpose argument.
theorem OMA.mp_unique {n : Type*} [Fintype n] [DecidableEq n] (M N N0 : Matrix n n ℝ)
    (h1 : M * N * M = M) (h2 : N * M * N = N) (h3 : (M * N).transpose = M * N)
    (h4 : (N * M).transpose = N * M)
    (k1 : M * N0 * M = M) (k2 : N0 * M * N0 = N0) (k3 : (M * N0).transpose = M * N0)
    (k4 : (N0 * M).transpose = N0 * M) : N = N0 := by
  have e1 : N = N0 * M * N := by
    calc N = N * M * N := h2.symm
      _ = N * (M * N0 * M) * N := by rw [k1]
      _ = (N * M) * (N0 * M) * N := by simp only [Matrix.mul_assoc]
      _ = (N * M).transpose * (N0 * M).transpose * N := by rw [h4, k4]
      _ = ((N0 * M) * (N * M)).transpose * N := by rw [Matrix.transpose_mul (N0 * M) (N * M)]
      _ = (N0 * (M * N * M)).transpose * N := by simp only [Matrix.mul_assoc]
      _ = (N0 * M).transpose * N := by rw [h1]
      _ = N0 * M * N := by rw [k4]
  have e2 : N0 * M * N = N0 := by
    calc N0 * M * N = N0 * (M * N0 * M) * N := by rw [k1]
      _ = N0 * ((M * N0) * (M * N)) := by simp only [Matrix.mul_assoc]
      _ = N0 * ((M * N0).transpose * (M * N).transpose) := by rw [h3, k3]
      _ = N0 * ((M * N) * (M * N0)).transpose := by rw [Matrix.transpose_mul (M * N) (M * N0)]
      _ = N0 * ((M * N * M) * N0).transpose := by simp only [Matrix.mul_assoc]
      _ = N0 * (M * N0).transpose := by rw [h1]
      _ = N0 * M * N0 := by rw [k3, Matrix.mul_assoc]
      _ = N0 := k2
  rw [e1, e2]

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  have hN : N = !![0, 0, 0, 2/3, -1/3; 0, 0, 0, -1/3, 2/3; 0, 0, 0, 1/3, 1/3;
      0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
    apply OMA.mp_unique M N _ h1 h2 h3 h4
    · subst hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
    · subst hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
    · subst hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
    · subst hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hs : ∑ i, ∑ j, N i j = 4 / 3 := by
    rw [hN]
    simp [Fin.sum_univ_five]
    norm_num
  refine ⟨hs, ?_⟩
  rintro ⟨k, hk⟩
  rw [hs] at hk
  have h3k : (4 : ℝ) = 3 * (k : ℝ) := by linarith
  have : (4 : ℤ) = 3 * k := by exact_mod_cast h3k
  omega
