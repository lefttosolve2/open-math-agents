import OMAStatements.S_mo_253112
import Mathlib

-- For signs s, t the energy is a + d + s t (b + c), at most a + d + |b + c|, with
-- equality for t = 1 and s the sign of b + c.

open OMA.S_mo_253112 in
theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  constructor
  · intro s t hs ht
    unfold energy
    have h1 := le_abs_self (b + c)
    have h2 := neg_abs_le (b + c)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> nlinarith
  · rcases le_total 0 (b + c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      unfold energy
      rw [abs_of_nonneg h]; ring
    · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
      unfold energy
      rw [abs_of_nonpos h]; ring
