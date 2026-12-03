import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, CategoryTheory.Iso.refl x, f⟩, ?_⟩, ?_⟩
    · ext
      simp
    · intro p q
      constructor
      · intro h
        have hh : p.left.inv ≫ p.right.hom = q.left.inv ≫ q.right.hom := by
          have h0 := congrArg CategoryTheory.Iso.hom h
          simpa using h0
        refine ⟨p.left.trans q.left.symm, ⟨?_, ?_⟩, ?_⟩
        · ext
          simp
        · ext
          simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
            CategoryTheory.Category.assoc]
          rw [← hh]
          simp
        · intro b hb
          have h1 := congrArg CategoryTheory.Iso.hom hb.1
          simp only [CategoryTheory.Iso.trans_hom] at h1
          ext
          simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom]
          rw [← h1]
          simp
      · rintro ⟨a, ha, -⟩
        rw [← ha.1, ← ha.2]
        ext
        simp
  · intro C D _ _ F x y p
    ext
    simp [OMA.S_mo_379473.restrictFiber]
