import OMAStatements.S_arxiv_2105_08580
import Mathlib

/-!
Both multisets of charged hook lengths are finite explicit computations, checked by evaluation,
and the counting claims are then evaluated on the explicit multisets. For e > 3 no element is
divisible by e because every element is nonzero and has absolute value at most 3.
-/

open OMA.S_arxiv_2105_08580 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by decide +kernel
  have h2 : H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by decide +kernel
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [h1]
    decide +kernel
  · rw [h1]
    decide +kernel
  · rw [h1]
    decide +kernel
  · intro e he
    rw [h1, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha hdiv
    simp at ha
    obtain ⟨c, hc⟩ := hdiv
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have h5 := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : ℤ) ≤ e by omega)
      omega
    · rw [hc0, mul_zero] at hc
      omega
    · have h5 := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : ℤ) ≤ e by omega)
      omega
  · rw [h2]
    decide +kernel
  · rw [h2]
    decide +kernel
