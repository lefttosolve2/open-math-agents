import OMAStatements.S_arxiv_2508_04396

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_04396.main := by
  rintro n r ⟨⟨m, hm, increasing, decreasing⟩, interlacing⟩ i j hij hj
  constructor
  · intro h
    by_cases hjm : j ≤ m
    · exact increasing i j hij hjm
    · exact ((interlacing i (by omega)).1).trans
        (decreasing j (n - 1 - i) (by omega) (by omega) (by omega))
  · intro h
    by_cases hmi : m ≤ i
    · exact decreasing i j hmi hij hj
    · have hreflect := (interlacing (n - j) (by omega)).2
      have hindex : n - (n - j) = j := by omega
      rw [hindex] at hreflect
      exact hreflect.trans (increasing (n - j + 1) i (by omega) (by omega))
