import OMAStatements.S_mo_449289
import Mathlib

open OMA.S_mo_449289 in
theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h2
    interval_cases n <;> decide +kernel
  · intro n h1 h2
    interval_cases n <;> decide +kernel
  · intro n h1 h2
    have : n ≤ 3 := by
      by_contra hn
      have : 12 ≤ f n := by
        unfold f
        have : 4 ≤ n := by omega
        have : 16 ≤ n ^ 2 := by nlinarith
        omega
      omega
    interval_cases n <;> decide +kernel
