import OMAStatements.S_mo_137659
import Mathlib

open OMA.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h1 : (x ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have h2 : (y ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1]
    have hy : (y - 1) * (y + 1) = 0 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h2]
    rcases mul_eq_zero.mp hx with hx | hx <;> rcases mul_eq_zero.mp hy with hy | hy
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; right; left; constructor <;> linarith
    · right; right; right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
