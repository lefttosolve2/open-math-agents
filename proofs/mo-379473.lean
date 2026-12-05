import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by simp⟩, ?_⟩
    intro p q
    constructor
    · intro h
      refine ⟨p.left.trans q.left.symm, ⟨by simp, ?_⟩, ?_⟩
      · rw [Iso.trans_assoc, ← h, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
      · rintro a ⟨ha1, _⟩
        rw [← ha1, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    · rintro ⟨a, ⟨ha1, ha2⟩, -⟩
      rw [← ha1, ← ha2]
      ext
      simp
  · intro C D _ _ F x y p
    ext
    simp [restrictFiber]
