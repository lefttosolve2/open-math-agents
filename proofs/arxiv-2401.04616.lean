import OMAStatements.S_arxiv_2401_04616

namespace OMA.P_arxiv_2401_04616
open OMA.S_arxiv_2401_04616

theorem solution :
    ∀ {I : Type} [Fintype I] (G : SimpleGraph I) [DecidableRel G.Adj]
      (q a : ℂˣ) (_ : ¬ IsOfFinOrder q) (i : I),
      y q a i 0 - rootMonomial G q a i (-1) =
        (weight i - simpleRoot G i) +
          (tildePsi G q a i (-3) - tildePsi G q a i (-1)) := by
  intro I _ G _ q a _ i
  dsimp only [rootMonomial, simpleRoot, tildePsi, y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, two_nsmul]
  norm_num
  abel

end OMA.P_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := OMA.P_arxiv_2401_04616.solution
