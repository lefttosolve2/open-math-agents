import OMAStatements.S_mo_291886

open OMA.S_mo_291886 Finset

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  classical
  have hvalid (f : Fin n → Fin n) (hf : f ∈ coveringLabelings G) :
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    obtain ⟨hneq, hsep, hlift⟩ := (mem_filter.mp hf).2
    let C : SimpleGraph (Set.range f) := {
      Adj x y := quotientAdj G f x.val y.val
      symm := ⟨by
        rintro x y ⟨a,b,hab,ha,hb⟩
        exact ⟨b,a,hab.symm,hb,ha⟩⟩
      loopless := ⟨by
        rintro x ⟨a,b,hab,ha,hb⟩
        exact hsep a b hab (ha.trans hb.symm)⟩ }
    let p (a : Fin n) : Set.range f := ⟨f a,⟨a,rfl⟩⟩
    refine ⟨C, fun _ _ => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨y,a,rfl⟩
      exact ⟨a,rfl⟩
    · exact fun a b h => ⟨a,b,h,rfl,rfl⟩
    · intro a y h
      obtain ⟨w,hw,he,hu⟩ := hlift a y.val h
      exact ⟨w,hw,Subtype.ext he, fun t ht ht' =>
        hu t ht (congrArg Subtype.val ht')⟩
    · intro hi
      obtain ⟨a,b,hab,he⟩ := hneq
      exact hab (hi he)
  refine ⟨hvalid, ?_, ?_⟩
  · rintro ⟨f,hf⟩
    obtain ⟨C,_,hC,hn⟩ := hvalid f hf
    exact ⟨Set.range f,C,_,hC,fun hi => hn (fun _ _ he => hi (Subtype.ext he))⟩
  · rintro ⟨V,C,f,⟨hs,hadj,hlift⟩,hn⟩
    letI : Finite V := Finite.of_surjective f hs
    letI : Fintype V := Fintype.ofFinite V
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Fintype.card_le_of_surjective f hs)
    let g : Fin n → Fin n := e ∘ f
    refine ⟨g, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · by_contra! h
      exact hn (fun a b eq => by
        by_contra hab
        exact h a b hab (congrArg e eq))
    · intro a b hab he
      exact C.ne_of_adj (hadj a b hab) (e.injective he)
    · rintro a y ⟨b,c,hbc,hba,hcy⟩
      have hba' : f b = f a := e.injective hba
      have hC : C.Adj (f a) (f c) := hba' ▸ hadj b c hbc
      obtain ⟨w,hw,he,hu⟩ := hlift a (f c) hC
      refine ⟨w,hw,(congrArg e he).trans hcy, ?_⟩
      exact fun t ht ht' => hu t ht (e.injective (ht'.trans hcy.symm))
