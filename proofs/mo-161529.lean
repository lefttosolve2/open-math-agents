import OMAStatements.S_mo_161529

open GromovHausdorff in
theorem OMA.solution : type_of% @OMA.S_mo_161529.main :=
  ⟨GHSpace, inferInstance, inferInstance, inferInstance, @toGHSpace, fun y => ⟨y.Rep, _, _, _, y.toGHSpace_rep⟩,
    fun _ _ => ⟨rfl, toGHSpace_eq_toGHSpace_iff_isometryEquiv⟩⟩
