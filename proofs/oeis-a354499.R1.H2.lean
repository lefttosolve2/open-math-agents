import OMAReductions.R_oeis_a354499_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a354499_R1.H2 := by
  show sInf {k : ℕ | ¬ ((2 * k + 1) ^ 2 + 2 * 326).Prime} = 18
  apply le_antisymm
  · apply Nat.sInf_le
    show ¬ ((2 * 18 + 1) ^ 2 + 2 * 326).Prime
    norm_num
  · apply le_csInf ⟨18, by show ¬ ((2 * 18 + 1) ^ 2 + 2 * 326).Prime; norm_num⟩
    intro k hk
    by_contra h
    push_neg at h
    simp only [Set.mem_setOf_eq] at hk
    interval_cases k <;> norm_num at hk
