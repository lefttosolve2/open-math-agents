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
    cases x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp [OMA.S_mo_371030.S]⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl (by simp)
      | succ m => exact Or.inr ⟨(m : ℕ∞), by simp [OMA.S_mo_371030.S]⟩
  · intro x
    exact add_zero x
  · intro x y
    exact (add_assoc x y 1).symm
  · intro x
    exact mul_zero x
  · intro x y
    show x * (y + 1) = x * y + x
    rw [mul_add, mul_one]
  · intro a
    exact ⟨⊤, by simp [OMA.S_mo_371030.S]⟩
