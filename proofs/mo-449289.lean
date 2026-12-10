import OMAStatements.S_mo_449289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h2; interval_cases n <;> decide +kernel
  · intro n h1 h2; interval_cases n <;> decide +kernel
  · intro n h1 h2
    have hn : n ≤ 8 := by
      by_contra h
      have : 8 < OMA.S_mo_449289.f n := by
        unfold OMA.S_mo_449289.f
        have : 9 * 9 ≤ n ^ 2 := by nlinarith
        omega
      omega
    interval_cases n <;> first | decide +kernel | (exfalso; revert h2; decide +kernel)
