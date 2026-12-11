import OMAStatements.S_mo_390798

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  have pushoutClosed :
      ∀ {A B A' B' : C} {i : A ⟶ B} {a : A ⟶ A'} {j : A' ⟶ B'} {b : B ⟶ B'},
        IsPushout a i j b → trivialCofibrations C i → trivialCofibrations C j := by
    intro A B A' B' i a j b square hi
    rw [← fibrations_llp] at hi ⊢
    exact (fibrations C).llp.of_isPushout square hi
  exact ⟨pushoutClosed, fun i X hi => pushoutClosed (IsPushout.of_coprod_inl_with_id i X) hi⟩
