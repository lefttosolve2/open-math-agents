import OMAStatements.S_arxiv_1901_03451

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro e hdiag hpair hdeg _ hout
  have d₂ := hdeg 2
  have d₃ := hdeg 3
  have d₆ := hdeg 6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at d₂ d₃ d₆
  change e 0 2 + (e 1 2 + (e 2 2 + (e 3 2 + (e 4 2 + (e 5 2 + e 6 2))))) = 3 at d₂
  change e 0 3 + (e 1 3 + (e 2 3 + (e 3 3 + (e 4 3 + (e 5 3 + e 6 3))))) = 3 at d₃
  change e 0 6 + (e 1 6 + (e 2 6 + (e 3 6 + (e 4 6 + (e 5 6 + e 6 6))))) = 3 at d₆
  have h₂ := hout 2 (by decide)
  have h₃ := hout 3 (by decide)
  have h₆ := hout 6 (by decide)
  have p₂₃ := hpair 2 3 (by decide)
  have p₂₆ := hpair 2 6 (by decide)
  have p₃₆ := hpair 3 6 (by decide)
  have z₂ := hdiag 2
  have z₃ := hdiag 3
  have z₆ := hdiag 6
  simp only [sum_insert (by decide : (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7))),
    sum_insert (by decide : (4 : Fin 7) ∉ ({5} : Finset (Fin 7))),
    sum_insert (by decide : (2 : Fin 7) ∉ ({3, 6} : Finset (Fin 7))),
    sum_insert (by decide : (3 : Fin 7) ∉ ({6} : Finset (Fin 7))),sum_singleton]
  omega
