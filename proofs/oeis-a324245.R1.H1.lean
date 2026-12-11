import OMAReductions.R_oeis_a324245_R1

-- Vaillant and Delarue's A324245. Reduction by @flcl42.
-- One-step coordinate calculation after @bobcy2015 (PR #219993).
-- LocalSymmetry uses Mathlib's iteration of a semiconjugacy.
open OMA.S_oeis_a324245

theorem OMA.solution : OMA.R_oeis_a324245_R1.H1 := by
  intro n k
  symm
  refine Function.Semiconj.iterate_right (f := fun x => 2*x+1) (ga := a) ?_ k n
  intro x
  dsimp only
  unfold a
  split_ifs <;> omega
