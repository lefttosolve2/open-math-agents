import OMAStatements.S_arxiv_2609_02346

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  intro n
  exact Nat.exists_infinite_primes (n + 1)
