import OMAStatements.S_mo_371030
import Mathlib

open OMA.S_mo_371030

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  constructor
  · refine ⟨?_, ?_, ?_, fun x => add_zero x, ?_, fun x => mul_zero x, ?_⟩
    · intro x
      cases x with
      | top => simp [S]
      | coe n => change ((n : ℕ∞) + 1) ≠ 0; norm_cast
    · intro x y h
      exact ENat.add_left_injective_of_ne_top (show (1 : ℕ∞) ≠ ⊤ by simp) h
    · intro x
      cases x with
      | top => exact Or.inr ⟨⊤, by simp [S]⟩
      | coe n =>
        cases n with
        | zero => exact Or.inl rfl
        | succ n => exact Or.inr ⟨n, by simp [S, Nat.cast_succ]⟩
    · intro x y
      simp [S, add_assoc]
    · intro x y
      simp [S, mul_add]
  · intro a
    exact ⟨⊤, by simp [S]⟩
