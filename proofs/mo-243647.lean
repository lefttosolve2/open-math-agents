import OMAStatements.S_mo_243647

namespace OMA.P_mo_243647

open OMA.S_mo_243647
open CategoryTheory CategoryTheory.Limits

theorem solution : type_of% @OMA.S_mo_243647.main := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hzl, hzr⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hzl, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hzr, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [CategoryTheory.epi_iff_surjective]
    constructor
    · intro hsurj a b
      rcases hsurj (a, b) with ⟨x | x, hx⟩
      · left; exact ⟨x, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2⟩
      · right; exact ⟨x, (Prod.mk.inj hx).2, (Prod.mk.inj hx).1⟩
    · intro h ⟨a, b⟩
      rcases h a b with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · exact ⟨Sum.inl x, Prod.ext h1 h2⟩
      · exact ⟨Sum.inr x, Prod.ext h2 h1⟩

end OMA.P_mo_243647

theorem OMA.solution : type_of% @OMA.S_mo_243647.main :=
  OMA.P_mo_243647.solution
