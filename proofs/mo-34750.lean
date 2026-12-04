import OMAStatements.S_mo_34750

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label hmap
  constructor
  · intro c hc h
    choose l hl using h
    refine ⟨l, fun j x => (hl x).1 ⟨j,rfl⟩,?_⟩
    intro s ls hs
    let f := hc.lift s
    have hfac (j : J) (x : s.pt) : c.π.app j (f x) = s.π.app j x :=
      ConcreteCategory.congr_hom (hc.fac s j) x
    refine ⟨fun x => f x,⟨hfac,?_⟩,?_⟩
    · intro x
      apply (hl _).2
      rintro _ ⟨j,rfl⟩
      change ls x ≤ label j (c.π.app j (f x))
      rw [hfac]
      exact hs j x
    · rintro g ⟨hg,_⟩
      have he : (↾g : s.pt ⟶ c.pt) = f := by
        apply hc.hom_ext
        intro j
        ext x
        exact (hg j x).trans (hfac j x).symm
      exact funext (ConcreteCategory.congr_hom he)
  · intro c hc h
    choose l hl using h
    refine ⟨l, fun j y => (hl _).1 ⟨j,y,rfl,rfl⟩,?_⟩
    intro s ls hs
    let f := hc.desc s
    have hfac (j : J) (x : X.obj j) : f (c.ι.app j x) = s.ι.app j x :=
      ConcreteCategory.congr_hom (hc.fac s j) x
    refine ⟨fun x => f x,⟨hfac,?_⟩,?_⟩
    · intro x
      apply (hl _).2
      rintro _ ⟨j,y,rfl,rfl⟩
      change label j y ≤ ls (f (c.ι.app j y))
      rw [hfac]
      exact hs j y
    · rintro g ⟨hg,_⟩
      have he : (↾g : c.pt ⟶ s.pt) = f := by
        apply hc.hom_ext
        intro j
        ext x
        exact (hg j x).trans (hfac j x).symm
      exact funext (ConcreteCategory.congr_hom he)
