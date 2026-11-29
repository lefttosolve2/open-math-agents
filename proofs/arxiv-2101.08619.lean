import OMAStatements.S_arxiv_2101_08619

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k hside
  obtain ⟨side, hside⟩ := hside
  constructor
  · rintro ⟨f, flip, hf⟩
    refine ⟨f, flip, fun u v huv => ⟨?_, (hf u v huv).2⟩⟩
    change f u ≠ f v
    intro h
    exact (hf u v huv).1 (congrArg Prod.fst h)
  · rintro ⟨f, flip, hf⟩
    exact ⟨fun v => (side v, (f v).2), flip, fun u v huv =>
      ⟨hside u v huv, (hf u v huv).2⟩⟩
