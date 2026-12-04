import OMAStatements.S_mo_30702
import Mathlib

-- The difference of the two sides factors as b (a+b+c) (c-a) Q / ((b+c)^2 (a+b)^2) with Q > 0.
theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hQ : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have hbc : (b + c) ≠ 0 := by positivity
  have hab : (a + b) ≠ 0 := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2)
      = b * (a + b + c) / ((b + c) ^ 2 * (a + b) ^ 2)
        * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) := by
    field_simp
    ring
  have hpos : 0 < b * (a + b + c) / ((b + c) ^ 2 * (a + b) ^ 2) := by positivity
  have iff1 : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hpos.ne'
      · exact h
    · exact Or.inr
  refine ⟨iff1, fun h => ?_⟩
  have := iff1.mp h
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · exact absurd h1 hQ.ne'
