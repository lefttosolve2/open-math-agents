import OMAStatements.S_mse_3805022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3805022.main := by
  intro A B hB hAB
  have ch : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have comm : A * A * B = B * (A * A) := by
    calc A * A * B = A * (A * B) := by rw [Matrix.mul_assoc]
      _ = A * (-(B * A)) := by rw [hAB]
      _ = -((A * B) * A) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((-(B * A)) * A) := by rw [hAB]
      _ = B * (A * A) := by rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h2 : A.trace • (A * B) = A.trace • (B * A) := by
    have h := comm
    rw [ch] at h
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at h
    exact sub_left_injective h
  by_cases ht : A.trace = 0
  · exact Or.inl ht
  right
  have hX : B * A = 0 := by
    rw [hAB, smul_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h2
    simp only [smul_eq_zero] at h2
    rcases h2 with h | h | h
    · norm_num at h
    · exact absurd h ht
    · exact h
  by_contra hd
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hd)
  have hAB0 : A * B = A * 0 := by rw [hAB, hX, neg_zero, Matrix.mul_zero]
  exact hB (hu.mul_left_cancel hAB0)
