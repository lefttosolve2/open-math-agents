import OMAStatements.S_mo_243647
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647 in
theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  refine ⟨?_, ?_⟩
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hz1, hz2⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hz1, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hz2, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [CategoryTheory.ofHom_epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨u, hu⟩ := h (a, b)
      rcases u with x | x
      · left
        simp only [Sum.elim_inl, Prod.mk.injEq] at hu
        exact ⟨x, hu.1, hu.2⟩
      · right
        simp only [Sum.elim_inr, Prod.mk.injEq] at hu
        exact ⟨x, hu.2, hu.1⟩
    · intro h ⟨a, b⟩
      rcases h a b with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
      · exact ⟨Sum.inl x, by simp [hx1, hx2]⟩
      · exact ⟨Sum.inr x, by simp [hx1, hx2]⟩
