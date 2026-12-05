import OMAStatements.S_arxiv_1908_01366

namespace OMA.P_arxiv_1908_01366

open OMA.S_arxiv_1908_01366 CategoryTheory

universe u

theorem solution : type_of% @OMA.S_arxiv_1908_01366.main :=
  fun {_ _} _ _ α => ⟨Over.mapPullbackAdj (nerveMap α.toFunctor)⟩

end OMA.P_arxiv_1908_01366

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366.main :=
  OMA.P_arxiv_1908_01366.solution
