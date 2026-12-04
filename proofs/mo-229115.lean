import OMAStatements.S_mo_229115

open OMA.S_mo_229115
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_229115.main := by
  intro C _ _ F _ A B α β s hs hβ x
  let p : A ⟶ B := s ≫ x
  let q : A ⟶ B := s ≫ F.map p ≫ β
  have hp : α ≫ p = x := by
    dsimp [p]
    rw [← Category.assoc, hs, Category.id_comp]
  have hq : α ≫ q = F.map p ≫ β := by
    dsimp [q]
    rw [← Category.assoc, hs, Category.id_comp]
  have hz : F.map q ≫ β = 0 := by
    dsimp [q]
    simp [Functor.map_comp, Category.assoc, hβ]
  refine ⟨-(p + q), ?_⟩
  change F.map (-(p + q)) ≫ β - α ≫ (-(p + q)) = x
  rw [Functor.map_neg, Functor.map_add, Preadditive.neg_comp,
    Preadditive.add_comp, Preadditive.comp_neg, Preadditive.comp_add,
    hp, hq, hz]
  abel
