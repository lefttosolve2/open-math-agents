import OMAStatements.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set in
theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  constructor
  · intro h A B f g _ _ _ _
    letI := h
    simp only [isInitial_iff_isEmpty]
    constructor
    · intro he
      by_contra! hn
      obtain ⟨a⟩ := hn.1
      obtain ⟨b⟩ := hn.2
      have hf : IsOpen (range f) := f.isOpenMap.isOpen_range
      have hg : IsOpen (range g) := g.isOpenMap.isOpen_range
      obtain ⟨_,⟨a',rfl⟩,b',hb⟩ := nonempty_preirreducible_inter hf hg ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
      obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback a' b' hb.symm
      exact he.false z
    · rintro (hA|hB)
      · exact ⟨fun z => hA.false (pullback.fst f g z)⟩
      · exact ⟨fun z => hB.false (pullback.snd f g z)⟩
  · intro h
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro u v huo hvo hu hv
    let U : S.Opens := ⟨u,huo⟩
    let V : S.Opens := ⟨v,hvo⟩
    have eq := h U.toScheme V.toScheme U.ι V.ι
    simp only [isInitial_iff_isEmpty] at eq
    have hpb : Nonempty (↑(pullback U.ι V.ι) : Type _) := by
      apply not_isEmpty_iff.mp
      intro e
      rcases eq.mp e with e|e
      · exact e.false ⟨hu.choose,hu.choose_spec⟩
      · exact e.false ⟨hv.choose,hv.choose_spec⟩
    obtain ⟨p⟩ := hpb
    let a := pullback.fst U.ι V.ι p
    let b := pullback.snd U.ι V.ι p
    have e : U.ι a = V.ι b := congrArg (fun k : pullback U.ι V.ι ⟶ S => k p) pullback.condition
    exact ⟨U.ι a,a.2,e.symm ▸ b.2⟩
