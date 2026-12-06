import OMAStatements.S_mo_356473

open CategoryTheory OMA.S_mo_356473

theorem OMA.solution : type_of% @OMA.S_mo_356473.main := by
  intro C _ T k
  refine ⟨⟨Quot.lift (fun r : OuterRep T k => pull T r.2.1 r.2.2) ?_,
    fun z => Quot.mk _ ⟨k, 𝟙 k, z⟩, ?_, ?_⟩, fun _ _ _ _ _ => rfl⟩
  · rintro _ _ ⟨f, h, z⟩
    induction z using Quot.ind with
    | _ r => simp [pull, Quot.map, Category.assoc]
  · refine Quot.ind ?_
    rintro ⟨i, f, z⟩
    simpa using Quot.sound (OuterSlide.step (T := T) (𝟙 k) f z)
  · refine Quot.ind ?_
    rintro ⟨p, g, x⟩
    simp [pull, Quot.map]
