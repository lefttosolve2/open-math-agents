import OMAStatements.S_mo_137659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  rcases q with ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hxx : (x ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hyy : (y ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx2 : x ^ 2 = 1 := by nlinarith
    have hy2 : y ^ 2 = 1 := by nlinarith
    have hx : x = 1 ∨ x = -1 := by
      have hp : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hp with he | he
      · left; linarith
      · right; linarith
    have hy : y = 1 ∨ y = -1 := by
      have hp : (y - 1) * (y + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hp with he | he
      · left; linarith
      · right; linarith
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy]
  · rintro (h | h | h | h) <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num
