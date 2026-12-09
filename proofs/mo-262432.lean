import OMAStatements.S_mo_262432

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_262432.main := by
  intro I _ _ A B C _ _ _ _ fA fB fC hAid hBid hCid hAcomp hBcomp hCcomp ι π hι hπ hinj hsurj hexact
  refine ⟨?_, ?_⟩
  · intro c hc
    let F : Iᵒᵖ ⥤ Type :=
      { obj := fun i => {b : B i.unop // π i.unop b = c i.unop}
        map := fun {i j} f => TypeCat.ofHom fun b => ⟨fB j.unop i.unop (leOfHom f.unop) b.1, by
          have := congrArg (fun φ => φ b.1) (hπ j.unop i.unop (leOfHom f.unop))
          simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
          rw [this, b.2, hc]⟩
        map_id := fun i => by
          ext b
          simp [hBid]
        map_comp := fun {i j k} f g => by
          ext b
          have := congrArg (fun φ => φ b.1)
            (hBcomp k.unop j.unop i.unop (leOfHom g.unop) (leOfHom f.unop))
          simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
          simpa using this.symm }
    have hfin : ∀ j : Iᵒᵖ, Finite (F.obj j) := fun j => by
      change Finite {b : B j.unop // π j.unop b = c j.unop}
      infer_instance
    have hne : ∀ j : Iᵒᵖ, Nonempty (F.obj j) := fun j => by
      obtain ⟨b, hb⟩ := hsurj j.unop (c j.unop)
      exact ⟨⟨b, hb⟩⟩
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
    refine ⟨fun i => (s (Opposite.op i)).1, ?_, fun i => (s (Opposite.op i)).2⟩
    intro i j h
    have := hs (j := Opposite.op j) (j' := Opposite.op i) (homOfLE h).op
    exact congrArg Subtype.val this
  · intro b hb h0
    choose a ha using fun i => (hexact i (b i)).mp (h0 i)
    refine ⟨a, ?_, ha⟩
    intro i j h
    apply hinj i
    have := congrArg (fun φ => φ (a j)) (hι i j h)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, ha j, ha i, hb i j h]
