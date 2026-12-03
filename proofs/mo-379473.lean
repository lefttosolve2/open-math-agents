import OMAStatements.S_mo_379473

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by simp⟩, fun p q => ?_⟩
    constructor
    · intro heq
      refine ⟨p.left.trans q.left.symm, ?_, ?_⟩
      · refine ⟨by simp [Iso.trans_assoc], ?_⟩
        ext
        have h1 := congrArg Iso.hom heq
        simp only [Iso.trans_hom, Iso.symm_hom] at h1 ⊢
        calc (p.left.hom ≫ q.left.inv) ≫ q.right.hom
            = p.left.hom ≫ (q.left.inv ≫ q.right.hom) := Category.assoc _ _ _
          _ = p.left.hom ≫ (p.left.inv ≫ p.right.hom) := by rw [← h1]
          _ = (p.left.hom ≫ p.left.inv) ≫ p.right.hom := (Category.assoc _ _ _).symm
          _ = p.right.hom := by rw [Iso.hom_inv_id, Category.id_comp]
      · intro a ha
        have h1 := congrArg (fun e => e.trans q.left.symm) ha.1
        simpa [Iso.trans_assoc] using h1
    · rintro ⟨a, ha, _⟩
      rw [← ha.1, ← ha.2]
      ext
      simp [Category.assoc]
  · intro C D _ _ F x y p
    ext
    simp [OMA.S_mo_379473.restrictFiber]
