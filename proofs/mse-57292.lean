import OMAStatements.S_mse_57292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_57292.main := by
  intro h
  obtain ⟨X, hX⟩ := h !![0, 1; 0, 0]
  have e00 := congrFun (congrFun hX 0) 0
  have e01 := congrFun (congrFun hX 0) 1
  have e10 := congrFun (congrFun hX 1) 0
  have e11 := congrFun (congrFun hX 1) 1
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hs : X 0 1 * (X 0 0 + X 1 1) = 1 := by linear_combination e01
  have h10 : X 1 0 * (X 0 0 + X 1 1) = 0 := by linear_combination e10
  have hs0 : X 0 0 + X 1 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact zero_ne_one hs
  have hx10 : X 1 0 = 0 := by
    rcases mul_eq_zero.mp h10 with h | h
    · exact h
    · exact absurd h hs0
  have hx00 : X 0 0 = 0 := by
    have h2 : X 0 0 ^ 2 = 0 := by linear_combination e00 - X 0 1 * hx10
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  have hx11 : X 1 1 = 0 := by
    have h2 : X 1 1 ^ 2 = 0 := by linear_combination e11 - X 0 1 * hx10
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  exact hs0 (by rw [hx00, hx11, add_zero])
