import OMAStatements.S_mse_577944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_577944.main := by
  intro A hA
  have cayley : A ^ 2 = (A 0 0 + A 1 1) • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.det_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdet : A.det = 0 := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_pow, Matrix.det_zero] at h
    exact pow_eq_zero_iff (by norm_num) |>.mp h
  rw [hdet, zero_smul, sub_zero] at cayley
  have key : ∀ k : ℕ, A ^ (k + 1) = (A 0 0 + A 1 1) ^ k • A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, ← sq, cayley, smul_smul, pow_succ]
  have h0 : (A 0 0 + A 1 1) ^ 2010 • A = 0 := by
    rw [← key 2010]
    exact hA
  rcases smul_eq_zero.mp h0 with h | h
  · have ht : A 0 0 + A 1 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h
    rw [cayley, ht, zero_smul]
  · rw [h]
    simp
