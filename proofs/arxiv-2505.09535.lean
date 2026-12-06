import OMAStatements.S_arxiv_2505_09535

namespace OMA.P_arxiv_2505_09535

open OMA.S_arxiv_2505_09535

theorem solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  apply Complex.ext
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, hB z.1 z.2]
    ring
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, hB z.1 z.2]

end OMA.P_arxiv_2505_09535

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main :=
  OMA.P_arxiv_2505_09535.solution
