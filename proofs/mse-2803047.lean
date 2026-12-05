import OMAStatements.S_mse_2803047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2803047.main := by
  intro a h0 hr
  have h5 : ∀ n, 5 ≤ a n := by
    intro n
    induction n with
    | zero => exact h0.ge
    | succ n ih =>
      have hx : 0 < a n := by linarith
      have e : a (n + 1) = a n + 1 / a n := by
        field_simp
        linarith [hr n]
      rw [e]
      have := one_div_pos.mpr hx
      linarith
  have sq : ∀ n, a (n + 1) ^ 2 = a n ^ 2 + 2 + 1 / a n ^ 2 := by
    intro n
    have hx : 0 < a n := by linarith [h5 n]
    have hx' : a n ≠ 0 := hx.ne'
    have e : a (n + 1) = a n + 1 / a n := by
      field_simp
      linarith [hr n]
    rw [e]
    first | (field_simp; ring) | field_simp
  have tb : ∀ n, 0 < 1 / a n ^ 2 ∧ 1 / a n ^ 2 ≤ 1 / 25 := by
    intro n
    have hx := h5 n
    constructor
    · exact one_div_pos.mpr (pow_pos (by linarith) 2)
    · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have low : ∀ n : ℕ, 25 + 2 * (n : ℝ) ≤ a n ^ 2 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [sq n]
      push_cast
      linarith [(tb n).1]
  have up : ∀ n : ℕ, a n ^ 2 ≤ 25 + 2 * (n : ℝ) + (n : ℝ) / 25 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [sq n]
      push_cast
      linarith [(tb n).2]
  have e1 : a 1000 ^ 2 = a 999 ^ 2 + 2 + 1 / a 999 ^ 2 := sq 999
  have l1 := low 999
  have u1 := up 1000
  push_cast at l1 u1
  have hlo : 2025 < a 1000 ^ 2 := by linarith [(tb 999).1]
  have hhi : a 1000 ^ 2 ≤ 2065 := by linarith
  have hpos := h5 1000
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · nlinarith
  · nlinarith
