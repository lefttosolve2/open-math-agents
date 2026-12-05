import OMAStatements.S_mo_243647
open OMA.S_mo_243647
open CategoryTheory CategoryTheory.Limits
namespace OMAAux_S_mo_243647
open CategoryTheory CategoryTheory.Limits
theorem main_aux :
    (∀ {C : Type} [Category C] {R B : C} (l r : R ⟶ B) [HasPullback r l],
      TestTransitive l r ↔
        ∃ z : pullback r l ⟶ R,
          z ≫ l = pullback.fst r l ≫ l ∧ z ≫ r = pullback.snd r l ≫ r) ∧
    (∀ {R B : Type} (l r : R → B),
      Epi (TypeCat.ofHom
        (Sum.elim (fun x => (l x, r x)) (fun x => (r x, l x)))) ↔
        ∀ a b : B, (∃ x, l x = a ∧ r x = b) ∨ (∃ x, l x = b ∧ r x = a))  := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro h
      exact h _ (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, h1, h2⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, h1, pullback.lift_fst_assoc]
      · rw [Category.assoc, h2, pullback.lift_snd_assoc]
  · intro R B l r
    rw [CategoryTheory.epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨x | x, hx⟩ := h (a, b)
      · exact Or.inl ⟨x, Prod.mk.inj hx⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hx
        exact Or.inr ⟨x, h2, h1⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · exact ⟨Sum.inl x, Prod.ext h1 h2⟩
      · exact ⟨Sum.inr x, Prod.ext h2 h1⟩
end OMAAux_S_mo_243647

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by exact @OMAAux_S_mo_243647.main_aux
