import OMAStatements.S_mo_34750

-- Problem: mo-34750
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label hmono
  refine ⟨?_, ?_⟩
  · intro c hc hglb
    choose l hl using hglb
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j x, c.π.app j (hc.lift s x) = s.π.app j x := fun j x =>
      CategoryTheory.types_congr_hom (hc.fac s j) x
    refine ⟨fun x => hc.lift s x, ⟨hfac, ?_⟩, ?_⟩
    · intro x
      apply (hl (hc.lift s x)).2
      rintro _ ⟨j, rfl⟩
      show ls x ≤ label j (c.π.app j (hc.lift s x))
      rw [hfac]
      exact hls j x
    · rintro f ⟨hf, _⟩
      have h := hc.uniq s (TypeCat.ofHom f)
        (fun j => CategoryTheory.ConcreteCategory.hom_ext _ _ (fun x => hf j x))
      funext x
      exact CategoryTheory.types_congr_hom h x
  · intro c hc hlub
    choose l hl using hlub
    refine ⟨l, fun j y => (hl _).1 ⟨j, y, rfl, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j y, hc.desc s (c.ι.app j y) = s.ι.app j y := fun j y =>
      CategoryTheory.types_congr_hom (hc.fac s j) y
    refine ⟨fun x => hc.desc s x, ⟨hfac, ?_⟩, ?_⟩
    · intro x
      apply (hl x).2
      rintro _ ⟨j, y, rfl, rfl⟩
      show label j y ≤ ls (hc.desc s (c.ι.app j y))
      rw [hfac]
      exact hls j y
    · rintro f ⟨hf, _⟩
      have h := hc.uniq s (TypeCat.ofHom f)
        (fun j => CategoryTheory.ConcreteCategory.hom_ext _ _ (fun y => hf j y))
      funext x
      exact CategoryTheory.types_congr_hom h x
