import OMAStatements.S_mo_255996

open CategoryTheory MonoidalCategory
open CategoryTheory.Localization.Monoidal

private abbrev Square := Finset (Fin 2)

private abbrev squareTensor : MonoidalCategoryStruct Square where
  tensorObj x y := x ⊔ y
  whiskerLeft x _ _ g := homOfLE (sup_le_sup_left (leOfHom g) x)
  whiskerRight f z := homOfLE (sup_le_sup_right (leOfHom f) z)
  tensorHom f g := homOfLE (sup_le_sup (leOfHom f) (leOfHom g))
  tensorUnit := ⊥
  associator x y z := eqToIso (sup_assoc x y z)
  leftUnitor x := eqToIso (bot_sup_eq x)
  rightUnitor x := eqToIso (sup_bot_eq x)

private abbrev squareMonoidal : MonoidalCategory Square :=
  letI : MonoidalCategoryStruct Square := squareTensor
  MonoidalCategory.ofTensorHom
    (by intros; subsingleton) (by intros; subsingleton) (by intros; subsingleton)
    (by intros; subsingleton) (by intros; subsingleton) (by intros; subsingleton)
    (by intros; subsingleton) (by intros; subsingleton) (by intros; subsingleton)

private abbrev squareSymmetric : @SymmetricCategory Square _ squareMonoidal :=
  let : MonoidalCategory Square := squareMonoidal
  { braiding := fun x y => eqToIso (sup_comm x y)
    braiding_naturality_right := by intros; subsingleton
    braiding_naturality_left := by intros; subsingleton
    hexagon_forward := by intros; subsingleton
    hexagon_reverse := by intros; subsingleton
    symmetry := by intros; subsingleton }

private theorem square_obstruction :
    let : MonoidalCategory Square := squareMonoidal
    ∃ (W : MorphismProperty Square),
      (∀ {X₁ X₂ Y₁ Y₂ : Square} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g)) ∧
      ∃ (A B Z : Square) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z)) := by
  let : MonoidalCategory Square := squareMonoidal
  let a : Square := ∅
  let b : Square := {0}
  let z : Square := {1}
  let W : MorphismProperty Square := fun X Y _ => X = a ∧ Y = b
  let f : a ⟶ b := homOfLE (by decide)
  refine ⟨W, ?_, a, b, z, f, ⟨rfl, rfl⟩, ?_⟩
  · rintro X₁ X₂ Y₁ Y₂ f₁ f₂ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨sup_idem _, sup_idem _⟩
  let meet : Square → Bool := fun p => decide (0 ∈ p ∧ 1 ∈ p)
  have hMeet : Monotone meet := by
    intro p q hp
    exact Bool.le_iff_imp.mpr fun ht => decide_eq_true (by
      obtain ⟨h0, h1⟩ := of_decide_eq_true ht
      exact ⟨hp h0, hp h1⟩)
  let F := hMeet.functor
  have hInv : W.IsInvertedBy F := by
    rintro X Y g ⟨rfl, rfl⟩
    exact (PartialOrder.isIso_iff_eq (F.map g)).2 rfl
  intro hIso
  have : IsIso (W.Q.map (f ▷ z)) := hIso
  have hBad : IsIso (F.map (f ▷ z)) :=
    (NatIso.isIso_map_iff (Localization.fac F hInv W.Q) _).mp (by
      change IsIso ((Localization.lift F hInv W.Q).map (W.Q.map (f ▷ z)))
      infer_instance)
  have he := (PartialOrder.isIso_iff_eq (F.map (f ▷ z))).mp hBad
  change false = true at he
  cases he

theorem OMA.solution : type_of% @OMA.S_mo_255996.main := by
  constructor
  ·
    intro C D _ _ _ _ W _ hTensor L _
    let : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W hTensor
    let ε : L.obj (𝟙_ C) ≅ L.obj (𝟙_ C) := Iso.refl _
    let M : MonoidalCategory (LocalizedMonoidal L W ε) := inferInstance
    let S : SymmetricCategory (LocalizedMonoidal L W ε) := inferInstance
    let LM : (toMonoidalCategory L W ε).Monoidal := inferInstance
    refine ⟨inferInstance, M, LM, S, ⟨?_⟩⟩
    exact (inferInstance : (toMonoidalCategory L W ε).Braided)
  · obtain ⟨W, hTensor, hBad⟩ := square_obstruction
    exact ⟨Square, inferInstance, squareMonoidal, squareSymmetric, W, hTensor, hBad⟩
