import OMAStatements.S_mo_30702
import Mathlib

open OMA.S_mo_30702 in
theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by positivity
  have hab : a + b ≠ 0 := by positivity
  have hQ : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      b * (a + b + c) * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) /
        ((b + c) ^ 2 * (a + b) ^ 2) := by
    field_simp
    ring
  have h1 : b * (a + b + c) ≠ 0 := by positivity
  have h2 : (b + c) ^ 2 * (a + b) ^ 2 ≠ 0 := by positivity
  have iff1 : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact absurd h h1
      · exact h
      · exact absurd h h2
    · intro h
      exact Or.inl (Or.inr h)
  refine ⟨iff1, fun h => ?_⟩
  rcases mul_eq_zero.1 (iff1.1 h) with h' | h'
  · linarith
  · linarith
