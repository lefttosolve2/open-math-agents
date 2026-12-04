import OMAStatements.S_arxiv_2505_09535

open OMA.S_arxiv_2505_09535

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  obtain ⟨x, y⟩ := z
  apply Complex.ext
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, Complex.div_re]
    ring
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, Complex.div_im, hB y x]
