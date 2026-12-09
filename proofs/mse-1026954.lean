import OMAStatements.S_mse_1026954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1026954.main := by
  intro a b c ha hb hc hne
  have k : ∀ x y : ℝ, 0 < x → 0 < y → x * y / (x + y) = (x + y) / 4 - (x - y) ^ 2 / (4 * (x + y)) := by
    intro x y hx hy
    have : x + y ≠ 0 := ne_of_gt (by linarith)
    first | (field_simp; ring) | field_simp
  rw [k b c hb hc, k c a hc ha, k a b ha hb]
  have p1 : 0 ≤ (b - c) ^ 2 / (4 * (b + c)) := by positivity
  have p2 : 0 ≤ (c - a) ^ 2 / (4 * (c + a)) := by positivity
  have p3 : 0 ≤ (a - b) ^ 2 / (4 * (a + b)) := by positivity
  have strict : 0 < (b - c) ^ 2 / (4 * (b + c)) ∨ 0 < (a - b) ^ 2 / (4 * (a + b)) := by
    by_cases hab : a = b
    · left
      have hbc : b ≠ c := fun h => hne ⟨hab, h⟩
      have hsq : 0 < (b - c) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
      exact div_pos hsq (by linarith)
    · right
      have hsq : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
      exact div_pos hsq (by linarith)
  rcases strict with s | s <;> linarith
