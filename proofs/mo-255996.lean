import OMAStatements.S_mo_255996

namespace OMA.X_mo_255996
open CategoryTheory Limits MonoidalCategory

theorem part1 {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
    (W : MorphismProperty C) [W.IsMultiplicative]
    (htens : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))
    (L : C ⥤ D) [L.IsLocalization W] :
    (L.prod L).IsLocalization (W.prod W) ∧
      (∃ M : MonoidalCategory D,
        letI : MonoidalCategory D := M
        ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided) := by
  haveI : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W (fun f g hf hg => htens f g hf hg)
  refine ⟨inferInstance, ?_⟩
  let ε : L.obj (𝟙_ C) ≅ L.obj (𝟙_ C) := Iso.refl _
  exact ⟨(inferInstance : MonoidalCategory (LocalizedMonoidal L W ε)),
    (inferInstance : (Localization.Monoidal.toMonoidalCategory L W ε).Monoidal),
    (inferInstance : SymmetricCategory (LocalizedMonoidal L W ε)),
    ⟨(inferInstance : (Localization.Monoidal.toMonoidalCategory L W ε).Braided)⟩⟩

abbrev T (i : Fin 3) : Type := {x : Bool // i ≠ 1 → x = false}

def tmap (i j : Fin 3) (x : T i) : T j :=
  ⟨if j = 1 then x.1 else false, by intro hj; simp [hj]⟩

theorem tmap_id (i : Fin 3) (x : T i) : tmap i i x = x := by
  apply Subtype.ext
  by_cases h : i = 1
  · simp [tmap, h]
  · simp [tmap, h, x.2 h]

theorem tmap_comp (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k) (x : T i) :
    tmap i k x = tmap j k (tmap i j x) := by
  apply Subtype.ext
  by_cases hk : k = 1
  · subst hk
    by_cases hj : j = 1
    · subst hj; simp [tmap]
    · have hi : i ≠ 1 := by
        intro hi; subst hi; apply hj; exact le_antisymm hjk hij
      simp [tmap, hj, x.2 hi]
  · simp [tmap, hk]

theorem T_sub (i : Fin 3) (hi : i ≠ 1) (a b : T i) : a = b :=
  Subtype.ext ((a.2 hi).trans (b.2 hi).symm)

/-- The test functor on the chain 0 < 1 < 2: the middle object has two elements. -/
def F : Fin 3 ⥤ Type where
  obj i := T i
  map {i j} _ := TypeCat.ofHom (tmap i j)
  map_id i := by
    ext x
    exact congrArg Subtype.val (tmap_id i x)
  map_comp {i j k} f g := by
    ext x
    exact congrArg Subtype.val (tmap_comp i j k (leOfHom f) (leOfHom g) x)

theorem iso_mid {C : Type*} [Category* C] {A B X Y : C} (p : A ⟶ X) (f : X ⟶ Y) (q : Y ⟶ B)
    [IsIso p] [IsIso q] (h : IsIso (p ≫ f ≫ q)) : IsIso f := by
  have : IsIso (f ≫ q) := IsIso.of_isIso_comp_left p _
  exact IsIso.of_isIso_comp_right f q

theorem h02 : (0 : Fin 3) ≤ 2 := by decide

def Wc : MorphismProperty (Fin 3) := fun X Y _ => X = 0 ∧ Y = 2

theorem coprod_eq (X Y : Fin 3) : (X ⨿ Y : Fin 3) = max X Y := by
  apply le_antisymm
  · exact leOfHom (coprod.desc (homOfLE (le_max_left X Y)) (homOfLE (le_max_right X Y)))
  · exact max_le (leOfHom (coprod.inl : X ⟶ X ⨿ Y)) (leOfHom (coprod.inr : Y ⟶ X ⨿ Y))

theorem part2 :
    ∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z)) := by
  letI M : MonoidalCategory (Fin 3) := monoidalOfHasFiniteCoproducts (Fin 3)
  refine ⟨Fin 3, inferInstance, M, symmetricOfHasFiniteCoproducts (Fin 3), Wc, ?_, ?_⟩
  · intro X₁ X₂ Y₁ Y₂ f g hf hg
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := hg
    show ((0 : Fin 3) ⨿ 0) = 0 ∧ ((2 : Fin 3) ⨿ 2) = 2
    rw [coprod_eq, coprod_eq]
    decide
  · refine ⟨0, 2, 1, homOfLE h02, ⟨rfl, rfl⟩, ?_⟩
    have hF : Wc.IsInvertedBy F := by
      intro X Y f hf
      obtain ⟨rfl, rfl⟩ := hf
      rw [isIso_iff_bijective]
      constructor
      · intro a b _
        exact T_sub 0 (by decide) a b
      · intro b
        exact ⟨⟨false, fun _ => rfl⟩, T_sub 2 (by decide) _ _⟩
    intro hiso
    have h2 := Functor.map_isIso (Localization.Construction.lift F hF)
      (Wc.Q.map (homOfLE h02 ▷ (1 : Fin 3)))
    have h3 : IsIso (F.map (homOfLE h02 ▷ (1 : Fin 3))) := by
      have e := Functor.congr_hom (Localization.Construction.fac F hF)
        (homOfLE h02 ▷ (1 : Fin 3))
      have h2' : IsIso ((Wc.Q ⋙ Localization.Construction.lift F hF).map
          (homOfLE h02 ▷ (1 : Fin 3))) := h2
      rw [e] at h2'
      exact iso_mid _ _ _ h2'
    rw [isIso_iff_bijective] at h3
    have e1 : ((0 : Fin 3) ⊗ (1 : Fin 3) : Fin 3) = 1 := by
      show ((0 : Fin 3) ⨿ 1) = 1
      rw [coprod_eq]; decide
    have e2 : ((2 : Fin 3) ⊗ (1 : Fin 3) : Fin 3) = 2 := by
      show ((2 : Fin 3) ⨿ 1) = 2
      rw [coprod_eq]; decide
    let a : T ((0 : Fin 3) ⊗ (1 : Fin 3)) := ⟨true, fun h => absurd e1 h⟩
    let b : T ((0 : Fin 3) ⊗ (1 : Fin 3)) := ⟨false, fun _ => rfl⟩
    have hab : a = b := by
      apply h3.1
      exact T_sub ((2 : Fin 3) ⊗ (1 : Fin 3)) (by rw [e2]; decide) _ _
    have := congrArg Subtype.val hab
    simp [a, b] at this


theorem main' :
    (∀ {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative]
      (_ : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g))
      (L : C ⥤ D) [L.IsLocalization W],
      (L.prod L).IsLocalization (W.prod W) ∧
        (∃ M : MonoidalCategory D,
          letI : MonoidalCategory D := M
          ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided)) ∧
    (∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z))) :=
  ⟨@fun _ _ _ _ _ _ W _ h L _ => part1 W (fun f g hf hg => h f g hf hg) L, part2⟩

end OMA.X_mo_255996

theorem OMA.solution : type_of% @OMA.S_mo_255996.main := by
  exact OMA.X_mo_255996.main'
