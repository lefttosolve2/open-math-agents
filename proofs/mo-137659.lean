import OMAStatements.S_mo_137659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  change ((q.1 ^ 2 - 1) ^ 2 + (q.2 ^ 2 - 1) ^ 2 = 0) ↔
    q = (1, 1) ∨ q = (1, -1) ∨ q = (-1, 1) ∨ q = (-1, -1)
  constructor
  · rintro h
    rcases q with ⟨x, y⟩
    have hx2 : x ^ 2 = 1 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy2 : y ^ 2 = 1 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx : x = 1 ∨ x = -1 := by
      have hh : (x - 1) * (x + 1) = 0 := by nlinarith [hx2]
      rcases mul_eq_zero.mp hh with hl | hr
      · left; linarith
      · right; linarith
    have hy : y = 1 ∨ y = -1 := by
      have hh : (y - 1) * (y + 1) = 0 := by nlinarith [hy2]
      rcases mul_eq_zero.mp hh with hl | hr
      · left; linarith
      · right; linarith
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num
