import OMAStatements.S_mo_379473

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  constructor
  · intro C _ x y f
    refine ⟨⟨⟨x,Iso.refl _,f⟩,by ext; simp⟩,?_⟩
    intro p q
    constructor
    · intro h
      have hh := congrArg Iso.hom h
      change p.left.inv ≫ p.right.hom = q.left.inv ≫ q.right.hom at hh
      refine ⟨p.left.trans q.left.symm, ⟨by ext; simp, ?_⟩, ?_⟩
      · ext
        simp [Category.assoc, ← hh]
      · intro b hb
        have he := congrArg Iso.hom hb.1
        change b.hom ≫ q.left.hom = p.left.hom at he
        ext
        simp [← he]
    · rintro ⟨a,ha,_⟩
      rw [← ha.1, ← ha.2]
      ext
      simp
  · intro C D _ _ F x y p
    ext
    simp [restrictFiber]
