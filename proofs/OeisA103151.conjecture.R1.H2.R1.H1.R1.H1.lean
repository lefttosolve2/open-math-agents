import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! A finite check over `n ≤ 120`, evaluated by the kernel. -/

open OeisA103151

theorem all_small : ∀ n < 121, 4 ≤ n → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 → a n ≥ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h120
  exact all_small n (by omega) h4
