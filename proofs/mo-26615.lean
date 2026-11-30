import OMAStatements.S_mo_26615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26615.main := by
  refine ⟨1 / 10000, by norm_num, fun x y h0 hδ => ?_⟩
  simp only [OMA.S_mo_26615.f]
  have hy2 : y ^ 2 < 1 / 10000 := by nlinarith [sq_nonneg x]
  have hy4 : y ^ 4 < 1 / 100000000 := by
    have := sq_nonneg y
    nlinarith
  have hsq : 10000 * x * y ^ 8 ≤ x ^ 2 * y ^ 2 + 25000000 * y ^ 14 := by
    nlinarith [sq_nonneg (x * y - 5000 * y ^ 7)]
  have hy10 : 0 ≤ y ^ 10 := by positivity
  have hx10 : 0 ≤ x ^ 10 := by positivity
  have key : 25000000 * y ^ 14 ≤ y ^ 10 / 4 := by
    have : y ^ 14 = y ^ 10 * y ^ 4 := by ring
    rw [this]; nlinarith
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hx : x ≠ 0 := by rintro rfl; simp at h0
    have : 0 < x ^ 10 := by positivity
    simp; linarith
  · have : 0 < y ^ 10 := by positivity
    norm_num
    nlinarith
