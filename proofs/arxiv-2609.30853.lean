import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hpos h0 hstep n
  norm_num at h0
  have hb : ∀ k, e k ≤ 1 / 8 := by
    intro k
    induction k with
    | zero => linarith
    | succ k ih =>
      have := mul_nonneg (hpos k) (sub_nonneg.mpr ih)
      nlinarith [hstep k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := mul_nonneg (hpos n) (sub_nonneg.mpr (hb n))
    nlinarith [hstep n]
