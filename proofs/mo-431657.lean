import OMAStatements.S_mo_431657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  refine ⟨2, 2, 5, ![!![1,0;0,0], !![0,1;0,0], !![0,0;0,1], 0, 0], ![1, 0, 1, 0, 0],
    by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have h' : ∀ u v : Fin 2 → ℝ,
      (1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2 ≤
        (1 - u 0 * v 0) ^ 2 + (u 0 * v 1) ^ 2 + (1 - u 1 * v 1) ^ 2 := by
    intro u v
    have := h u v
    simp [Fin.sum_univ_five, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this
    linarith
  have hσ : 0 < (1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have h1 : (1 - x 0 * y 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have h2 : (x 0 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have h3 : (1 - x 1 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have e1 : x 0 * y 0 = 1 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    have e2 : x 0 * y 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
    have e3 : x 1 * y 1 = 1 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      linarith
    rcases mul_eq_zero.mp e2 with h0 | h0
    · rw [h0] at e1
      simp at e1
    · rw [h0] at e3
      simp at e3
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε ≤ ((1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2) / 2 :=
    ⟨min 1 (((1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2) / 2),
      lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have key := h' ![1, 1 / ε] ![1, ε]
  have e : (1 : ℝ) / ε * ε = 1 := one_div_mul_cancel hε.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at key
  rw [e] at key
  nlinarith
