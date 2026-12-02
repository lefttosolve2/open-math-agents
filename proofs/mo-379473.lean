import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨fun {C} _ x y f => ⟨⟨⟨x, Iso.refl x, f⟩, by ext; simp⟩, fun p q => ?_⟩, ?_⟩
  · constructor
    · intro h
      refine ⟨p.left.trans q.left.symm, ⟨by ext; simp, ?_⟩, ?_⟩
      · have h2 := congrArg Iso.hom h
        simp only [Iso.trans_hom, Iso.symm_hom] at h2
        ext
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [← h2]
        simp
      · intro a ha
        ext
        have := congrArg Iso.hom ha.1
        simp at this
        simp [← this]
    · rintro ⟨a, ⟨h1, h2⟩, -⟩
      ext
      rw [← h1, ← h2]
      simp
  · intro C D _ _ F x y p
    ext
    simp [OMA.S_mo_379473.restrictFiber]
