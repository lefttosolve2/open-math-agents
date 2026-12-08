import OMAStatements.S_mse_3050353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3050353.main := by
  intro n A hA h
  have hA2 : A ^ 2 = -1 := by
    obtain ⟨u, rfl⟩ := hA
    have h1 : (u : Matrix (Fin n) (Fin n) ℝ) * ((u : Matrix (Fin n) (Fin n) ℝ) ^ 2 + 1) = 0 := by
      rw [mul_add, mul_one, ← pow_succ']
      exact h
    have h2 := (Units.mul_right_eq_zero u).mp h1
    exact eq_neg_of_add_eq_zero_left h2
  constructor
  · rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul], hA2, neg_one_sq, Matrix.det_one]
  · have hd := congrArg Matrix.det hA2
    rw [Matrix.det_pow, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at hd
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hd
      nlinarith [sq_nonneg A.det]
