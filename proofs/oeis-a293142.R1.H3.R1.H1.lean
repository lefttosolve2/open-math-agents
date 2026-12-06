import OMAReductions.R_oeis_a293142_R1_H3_R1
import Mathlib

open OMA.S_oeis_a293142

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H1 := by
  change Nat.Prime 3121 ∧ IsCircPrime 5 3121 ∧ ¬ ∀ d ∈ Nat.digits 5 3121, d = 1
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    have length : (Nat.digits 5 3121).length = 5 := by decide +kernel
    rw [length] at hi
    interval_cases i
    · change Nat.Prime 3121
      norm_num
    · change Nat.Prime 1249
      norm_num
    · change Nat.Prime 2749
      norm_num
    · change Nat.Prime 3049
      norm_num
    · change Nat.Prime 3109
      norm_num
  · intro h
    exact (by decide : (4 : ℕ) ≠ 1) (h 4 (by decide +kernel))
