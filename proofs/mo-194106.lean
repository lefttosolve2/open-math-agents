import OMAStatements.S_mo_194106

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_194106.main :=
  ⟨⟨AddCommGrpCat.adj⟩, Abelian.DoldKan.equivalence, ⟨(AddCommGrpCat.adj.whiskerRight _).comp Abelian.DoldKan.equivalence.toAdjunction⟩⟩
