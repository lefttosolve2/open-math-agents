import OMAStatements.S_mo_30702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by positivity
  have hab : a + b ≠ 0 := by positivity
  have hQ : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by
    positivity
  have hden : (b + c) ^ 2 * (a + b) ^ 2 ≠ 0 := by positivity
  have hnum : b * (a + b + c) ≠ 0 := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2)
      = b * (a + b + c) *
          ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)))
        / ((b + c) ^ 2 * (a + b) ^ 2) := by
    field_simp
    ring
  have hiff : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    constructor
    · intro h
      have h0 : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) = 0 :=
        sub_eq_zero.mpr h
      rw [key, div_eq_zero_iff] at h0
      rcases h0 with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hnum
        · exact h2
      · exact absurd h1 hden
    · intro h
      apply sub_eq_zero.mp
      rw [key, h, mul_zero, zero_div]
  refine ⟨hiff, fun h => ?_⟩
  have h2 := hiff.mp h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hQ.ne'
