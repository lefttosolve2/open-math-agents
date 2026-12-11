import OMAStatements.S_arxiv_1911_08742

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := fun h =>
  let ⟨x, y, _, _, h3⟩ := h 3 1 3 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (.inr ⟨Int.not_even_one, even_two⟩) 3 Nat.prime_three
  h3 ⟨x + 2 * y + 1, by push_cast; ring⟩
