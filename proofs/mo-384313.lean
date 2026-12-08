import OMAStatements.S_mo_384313

open CategoryTheory OMA.S_mo_384313

theorem OMA.solution : type_of% @OMA.S_mo_384313.main := by
  refine ⟨fun X n => FreeMonoid.lift fun x => .ofList (List.ofFn fun i : Fin (n + 2) => X.δ i x),
    fun X n w => ?_, fun f n => ?_, fun X x i j h => ?_⟩
  · induction w using FreeMonoid.inductionOn <;> simp_all
  · ext x
    apply FreeMonoid.toList.injective
    simp only [MonoidHom.comp_apply, FreeMonoid.map_of, FreeMonoid.lift_eval_of, FreeMonoid.toList_map,
      FreeMonoid.toList_ofList, List.map_ofFn]
    congr 1
    funext i
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) x
  · have := congrArg (fun w => (FreeMonoid.toList w).length) h
    simp at this
