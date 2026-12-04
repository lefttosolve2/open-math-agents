import OMAStatements.S_mo_371030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    show x + 1 ≠ 0
    simp
  · intro x y h
    exact ENat.add_left_injective_of_ne_top ENat.one_ne_top h
  · intro x
    rcases eq_or_ne x 0 with h0 | h0
    · left
      exact h0
    · right
      refine ⟨x - 1, ?_⟩
      show x = x - 1 + 1
      exact (tsub_add_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0))).symm
  · intro x
    exact add_zero x
  · intro x y
    show x + (y + 1) = x + y + 1
    exact (add_assoc x y 1).symm
  · intro x
    exact mul_zero x
  · intro x y
    show x * (y + 1) = x * y + x
    rw [mul_add, mul_one]
  · intro a
    refine ⟨⊤, ?_⟩
    show (⊤ : ℕ∞) + 1 + a = ⊤
    simp
