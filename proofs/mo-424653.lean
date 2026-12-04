import OMAStatements.S_mo_424653
import Mathlib

open OMA.S_mo_424653

theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K inst n m hn hm ζ η s t hζ hη
  have hz : ζ ≠ 0 := by
    intro h
    subst ζ
    simp [Nat.ne_of_gt hn] at hζ
  have he : η ≠ 0 := by
    intro h
    subst η
    simp [Nat.ne_of_gt hm] at hη
  constructor
  · simp [mul_pow, hζ, hη]
  · constructor <;> simp [← mul_assoc, hz, he]