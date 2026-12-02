import OMAStatements.S_mo_18124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  have key : ∀ (n : ℕ) (f : ZMod n → ZMod n), OMA.S_mo_18124.FirstRow f ↔
      f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y) := by
    intro n f
    constructor
    · rintro ⟨L, h0, hd, hc, hi, ht⟩
      have hL : ∀ x y, L x y = x + f (y - x) := by
        intro x y
        have := ht x 0 (y - x)
        rw [add_zero, add_sub_cancel, h0] at this
        exact this
      refine ⟨?_, ?_, ?_⟩
      · rw [← h0]; exact hd 0
      · intro y
        have := hi 0 y
        rw [h0, h0] at this
        exact this
      · intro y
        have h1 := hc 0 y
        rw [h0, hL y 0] at h1
        simpa using h1
    · rintro ⟨h0, hinv, hc⟩
      refine ⟨fun x y => x + f (y - x), ?_, ?_, ?_, ?_, ?_⟩
      · intro y; simp
      · intro x; simp [h0]
      · intro x y
        show x + f (y - x) = y + f (x - y)
        rw [hc (y - x), neg_sub]; ring
      · intro x y
        show x + f (x + f (y - x) - x) = y
        rw [add_sub_cancel_left, hinv]; ring
      · intro t x y
        show t + x + f (t + y - (t + x)) = t + (x + f (y - x))
        rw [add_sub_add_left_eq_sub]; ring
  refine ⟨fun n _ f => key n f, ⟨fun y => -y, ?_, ?_, ?_, ?_⟩⟩
  · intro y; simp
  · decide
  · decide
  · rw [key]
    rintro ⟨-, -, h⟩
    have := h 1
    revert this
    decide
