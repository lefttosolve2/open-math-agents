import OMAStatements.S_mo_411878
import Mathlib

open OMA.S_mo_411878


theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB sA sB
  have pA : ∀ n, ((A n).1 + (A n).2 + n) % 2 = 0 := by
    intro n
    induction n with
    | zero => rw [hA]; rfl
    | succ n ih =>
      rcases sA n with h | h | h | h <;> rw [h] <;> push_cast <;> omega
  have pB : ∀ n, ((B n).1 + (B n).2 + n) % 2 = 1 := by
    intro n
    induction n with
    | zero => rw [hB]; simpa using hab
    | succ n ih =>
      rcases sB n with h | h | h | h <;> rw [h] <;> push_cast <;> omega
  intro n h
  have h1 := pA n
  have h2 := pB n
  rw [h] at h1
  omega
