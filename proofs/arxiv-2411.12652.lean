import OMAStatements.S_arxiv_2411_12652
import Mathlib

open OMA.S_arxiv_2411_12652 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hω
  constructor
  · simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hω, ← hn]
    linarith
  · intro i hi
    have h1 := (C i).attached
    have h2 := (C i).treeLegs
    have h3 := (C i).noOmegaEdge
    simp only [Component.excess, Component.genus]
    rcases Nat.eq_zero_or_pos (C i).loops with hl | hl
    · have h2' := h2 hl
      have h3' := h3 hl
      by_cases he : (C i).epsilon = 0
      · by_cases hnum : (C i).numbered = 0
        · have h3'' := h3' he hnum
          omega
        · omega
      · omega
    · omega
