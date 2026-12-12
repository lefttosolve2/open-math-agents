import OMAStatements.S_oeis_a221834
import Mathlib

/-!
# oeis-a221834 is false: the identity a (n + 1) = frozenCount n fails at n = 8

The two sides agree for n = 1, ..., 7 (1, 2, 3, 7, 13, 27, 54) but a 9 = 111 while
frozenCount 8 = 110.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := h 8 (by norm_num)
  exact absurd h8 (by decide)
