import OMAStatements.S_mo_379473

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  constructor
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by simp⟩, ?_⟩
    intro p q
    constructor
    · intro h
      have h' := congrArg Iso.hom h
      refine ⟨p.left.trans q.left.symm, ⟨?_, ?_⟩, ?_⟩
      · ext
        simp
      · ext
        simpa using (congrArg (fun g : x ⟶ y => p.left.hom ≫ g) h').symm
      · intro a ha
        have hleft := congrArg Iso.hom ha.1
        ext
        simpa using congrArg (fun g : p.obj ⟶ x => g ≫ q.left.inv) hleft
    · rintro ⟨a, ha, _⟩
      obtain ⟨hl, hr⟩ := ha
      rw [← hl, ← hr]
      ext
      simp
  · intro C D _ _ F x y p
    ext
    simp [restrictFiber]
