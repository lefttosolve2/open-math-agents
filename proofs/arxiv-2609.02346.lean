import OMAStatements.S_arxiv_2609_02346

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  intro n
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hnp, hp⟩
