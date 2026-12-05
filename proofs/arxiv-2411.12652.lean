import OMAStatements.S_arxiv_2411_12652

open OMA.S_arxiv_2411_12652

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hω
  constructor
  · have : (∑ i ∈ s, (C i).excess) = 3 * (∑ i ∈ s, (C i).genus) + 2 * (∑ i ∈ s, ((C i).numbered : ℤ))
        - 2 * (∑ i ∈ s, ((C i).omega : ℤ)) := by
      simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [this, hω, hg, hn]; ring
  · intro i _
    have h1 := (C i).attached
    have h2 := (C i).treeLegs
    have h3 := (C i).noOmegaEdge
    simp only [Component.excess, Component.genus]
    rcases Nat.eq_zero_or_pos (C i).loops with hl | hl
    · have h2' := h2 hl
      have h3' := h3 hl
      rw [hl]
      rcases Nat.eq_zero_or_pos (C i).epsilon with he | he
      · rcases Nat.eq_zero_or_pos (C i).numbered with hn0 | hn0
        · have := h3' he hn0; omega
        · omega
      · omega
    · omega
