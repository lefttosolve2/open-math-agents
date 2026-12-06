import OMAStatements.S_mo_500554

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_500554.main := by
  intro A B C _ _ _ _ R U F F' adj _ h
  have : ∀ X : A, Epi ((Functor.whiskerLeft R adj.counit).app X) := by
    intro X
    exact Cofork.IsColimit.epi (h (R.obj X))
  exact NatTrans.epi_of_epi_app _
