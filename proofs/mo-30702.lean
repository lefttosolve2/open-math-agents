import OMAStatements.S_mo_30702
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      b * (a + b + c) / ((a + b) ^ 2 * (b + c) ^ 2) *
        ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) := by
    have h1 : b + c ≠ 0 := by positivity
    have h2 : a + b ≠ 0 := by positivity
    field_simp
    ring
  have hK : 0 < b * (a + b + c) / ((a + b) ^ 2 * (b + c) ^ 2) := by positivity
  have hM : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have hiff : b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right hK.ne']
  refine ⟨hiff, fun h => ?_⟩
  have := hiff.1 h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith
