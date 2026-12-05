import OMAStatements.S_mo_440930

open OMA.S_mo_440930

namespace OMA.P_mo_440930

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- the automorphism `-1` of the identity functor -/
def negIso (C : Type 1) [Category.{0} C] [Preadditive C] : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => ⟨-𝟙 X, -𝟙 X, by simp, by simp⟩) (by intro X Y f; simp)

theorem id_eq_neg {C : Type 1} [Category.{0} C] [Preadditive C] {X Y : C} (f : X ⟶ Y)
    [IsIso f] (h : -f = f) : 𝟙 Y = -𝟙 Y := by
  calc 𝟙 Y = inv f ≫ f := by simp
    _ = inv f ≫ (-f) := by rw [h]
    _ = -𝟙 Y := by simp

theorem one_ne : (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≠ -𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  have h2 := congrArg (fun g => (ModuleCat.Hom.hom g) (1 : ℚ)) h
  have h3 : (1 : ℚ) = -1 := h2
  norm_num at h3

theorem wl_neg {C : Type 1} [Category.{0} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (X : C) {Y Z : C} (f : Y ⟶ Z) : X ◁ (-f) = -(X ◁ f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel, MonoidalPreadditive.whiskerLeft_zero]

theorem cex : HasRightUnitCounterexample (ModuleCat.{0} ℚ) := by
  refine ⟨associatorNatIso _, leftUnitorNatIso _ ≪≫ negIso _, 𝟙_ _, 𝟙_ _, ?_⟩
  intro h
  have h' : (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom ≫
      (𝟙_ (ModuleCat.{0} ℚ)) ◁ ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (-𝟙 _)) =
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ (𝟙_ (ModuleCat.{0} ℚ)) := h
  rw [Preadditive.comp_neg, Category.comp_id, wl_neg,
    Preadditive.comp_neg, triangle] at h'
  have h4 : -((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ _)).hom) =
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ _)).hom := by
    rw [← Preadditive.neg_comp, h']
  exact one_ne (id_eq_neg _ h4)

end OMA.P_mo_440930

open CategoryTheory CategoryTheory.Limits MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  exact OMA.P_mo_440930.cex
