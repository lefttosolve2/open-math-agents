import OMAReductions.R_OeisA229232_conjecture_2_R1

/-!
# OeisA229232.conjecture_2, finite range `n ≤ 16`

Explicit cyclic arrangements of `1, ..., n`: every adjacent product `2 * a * b - 1` is
prime, including the wrap-around edge. Verified case by case by kernel evaluation.
-/

open OMA.R_OeisA229232_conjecture_2_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1.H1 := by
  intro n hn1 hn16
  interval_cases n
  · refine ⟨Equiv.ofBijective ![0, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 1, 2] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 1, 2, 3] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 2, 4, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 2, 1, 4, 5] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 2, 6, 5, 4, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 5, 6, 2, 4, 7, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 6, 5, 3, 8, 2, 4, 7, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 6, 9, 3, 5, 8, 2, 4, 7, 1] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 6, 9, 3, 2, 7, 1, 4, 5, 10, 8] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 9, 6, 5, 8, 10, 4, 1, 2, 7, 11] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 12, 6, 9, 8, 5, 10, 4, 1, 2, 7, 11] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 12, 6, 9, 11, 7, 1, 2, 4, 5, 10, 13, 8] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 3, 9, 6, 12, 11, 7, 1, 2, 14, 4, 5, 10, 13, 8] (by decide), ?_⟩
    decide +kernel +revert
  · refine ⟨Equiv.ofBijective ![0, 9, 3, 12, 6, 15, 11, 7, 1, 2, 14, 4, 5, 10, 13, 8] (by decide), ?_⟩
    decide +kernel +revert
