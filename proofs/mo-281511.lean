import OMAStatements.S_mo_281511

-- Credit: @nithinlw

namespace OMA_mo_281511_proof

open CategoryTheory Category Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SimplicialCategory OMA.S_mo_281511

universe u v

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (T : SimplicialTensoring C)

private lemma eHomEquiv_comp_left {D : Type*} [Category.{v} D] [SimplicialCategory D]
    {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet (f ≫ g) = eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g := by
  simp only [eHomEquiv_comp, tensorHom_def_assoc, MonoidalCategory.whiskerRight_id,
    ← unitors_equal, assoc, Iso.inv_hom_id_assoc, eHomWhiskerLeft]

private lemma eHomEquiv_comp_right {D : Type*} [Category.{v} D] [SimplicialCategory D]
    {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet (f ≫ g) = eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z := by
  simp only [eHomEquiv_comp, tensorHom_def', id_whiskerLeft,
    assoc, Iso.inv_hom_id_assoc, eHomWhiskerRight]

/-- On `SSet`, `eHomWhiskerLeft SSet K f` agrees with `(ihom K).map f`. -/
private lemma eHomWhiskerLeft_sset_eq_ihom_map (K : SSet.{v}) {L M : SSet.{v}} (f : L ⟶ M) :
    eHomWhiskerLeft SSet K f = (ihom K).map f := by
  apply MonoidalClosed.uncurry_injective
  ext X ⟨a, b⟩
  rfl

/-- Uncurrying a morphism composed with `postComp`. -/
private lemma uncurry_comp_postComp {K L : SSet.{v}} {X Y Z : C}
    (f : L ⟶ sHom K (sHom X Y) ⊗ sHom Y Z) :
    MonoidalClosed.uncurry (f ≫ postComp K X Y Z) =
      (K ◁ f) ≫ (α_ K (sHom K (sHom X Y)) (sHom Y Z)).inv ≫
        ((ihom.ev K).app (sHom X Y) ▷ sHom Y Z) ≫ sHomComp X Y Z := by
  change MonoidalClosed.uncurry (f ≫ MonoidalClosed.curry _) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- Naturality of `tensorAdjEquiv` in the simplicial set `K`. -/
private lemma tensorAdjEquiv_natural_middle (X : C) {K K' : SSet.{v}} (φ : K ⟶ K') (Y : C)
    (u : (T.tensor.obj X).obj K' ⟶ Y) :
    T.tensorAdjEquiv X K Y ((T.tensor.obj X).map φ ≫ u) =
      φ ≫ T.tensorAdjEquiv X K' Y u := by
  apply (eHomEquiv SSet).injective
  rw [eHomEquiv_comp_right]
  simp only [SimplicialTensoring.tensorAdjEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, id_comp, Equiv.apply_symm_apply, eHomEquiv_comp_right, assoc,
    T.homIso_natural_middle]

/-- Naturality of `tensorAdjEquiv` in `X`. -/
private lemma tensorAdjEquiv_natural_left {X X' : C} (h : X ⟶ X') (K : SSet.{v}) (Y : C)
    (u : (T.tensor.obj X').obj K ⟶ Y) :
    T.tensorAdjEquiv X K Y ((T.tensor.map h).app K ≫ u) =
      T.tensorAdjEquiv X' K Y u ≫ eHomWhiskerRight SSet h Y := by
  apply (eHomEquiv SSet).injective
  rw [eHomEquiv_comp_left]
  simp only [SimplicialTensoring.tensorAdjEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, id_comp, Equiv.apply_symm_apply, eHomEquiv_comp_right, assoc,
    T.homIso_natural_left]

/-- Enriched right naturality of `homIso` restricted to 0-simplices gives ordinary right naturality. -/
private lemma homIso_natural_right_ordinary (X : C) (K : SSet.{v}) {Y Z : C} (v : Y ⟶ Z) :
    eHomWhiskerLeft SSet ((T.tensor.obj X).obj K) v ≫ (T.homIso X K Z).hom =
      (T.homIso X K Y).hom ≫ eHomWhiskerLeft SSet K (eHomWhiskerLeft SSet X v) := by
  have h1 : eHomWhiskerLeft SSet ((T.tensor.obj X).obj K) v ≫ (T.homIso X K Z).hom =
      (T.homIso X K Y).hom ≫ (((ρ_ (sHom K (sHom X Y))).inv ≫
        (sHom K (sHom X Y) ◁ eHomEquiv SSet v)) ≫ postComp K X Y Z) := by
    dsimp [eHomWhiskerLeft]
    rw [assoc, assoc, assoc, T.homIso_natural_right]
    simp only [← whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  rw [h1]
  congr 1
  rw [eHomWhiskerLeft_sset_eq_ihom_map]
  apply MonoidalClosed.uncurry_injective
  refine (uncurry_comp_postComp _).trans ?_
  ext M ⟨k, h⟩
  rfl

/-- Naturality of `tensorAdjEquiv` in `Y`. -/
private lemma tensorAdjEquiv_natural_right (X : C) (K : SSet.{v}) {Y Z : C}
    (u : (T.tensor.obj X).obj K ⟶ Y) (v : Y ⟶ Z) :
    T.tensorAdjEquiv X K Z (u ≫ v) =
      T.tensorAdjEquiv X K Y u ≫ eHomWhiskerLeft SSet X v := by
  apply (eHomEquiv SSet).injective
  rw [eHomEquiv_comp_left]
  simp only [SimplicialTensoring.tensorAdjEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, id_comp, Equiv.apply_symm_apply, eHomEquiv_comp_left, assoc,
    homIso_natural_right_ordinary]

/-- Explicit formula for `tensorAdjEquiv` applied to `assocHomEquiv`. -/
private lemma tensorAdjEquiv_assocHomEquiv (X : C) (K L : SSet.{v}) (W : C)
    (u : (T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) :
    T.tensorAdjEquiv X (K ⊗ L) W (T.assocHomEquiv X K L W u) =
      MonoidalClosed.uncurry
        (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W u ≫ (T.homIso X K W).hom) := by
  dsimp [SimplicialTensoring.assocHomEquiv]
  exact (T.tensorAdjEquiv X (K ⊗ L) W).apply_symm_apply _

/-- Naturality of `assocHomEquiv` in `W`. -/
private lemma assocHomEquiv_natural (X : C) (K L : SSet.{v}) {W W' : C}
    (u : (T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) (v : W ⟶ W') :
    T.assocHomEquiv X K L W' (u ≫ v) = T.assocHomEquiv X K L W u ≫ v := by
  apply (T.tensorAdjEquiv X (K ⊗ L) W').injective
  rw [tensorAdjEquiv_natural_right, tensorAdjEquiv_assocHomEquiv, tensorAdjEquiv_assocHomEquiv]
  have h : (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W' (u ≫ v) ≫ (T.homIso X K W').hom) =
      (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W u ≫ (T.homIso X K W).hom) ≫
        (ihom K).map (eHomWhiskerLeft SSet X v) := by
    rw [tensorAdjEquiv_natural_right, assoc, homIso_natural_right_ordinary,
      eHomWhiskerLeft_sset_eq_ihom_map]
    exact (Category.assoc _ _ _).symm
  exact (congrArg (MonoidalClosed.uncurry (Y := L) (A := K) (X := sHom X W')) h).trans
    (MonoidalClosed.uncurry_natural_right _ _)

/-- Precomposing with `assocHom` is given by `assocHomEquiv`. -/
private lemma assocHom_comp (X : C) (K L : SSet.{v}) {W : C}
    (u : (T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) :
    T.assocHom X K L ≫ u = T.assocHomEquiv X K L W u := by
  rw [SimplicialTensoring.assocHom, ← assocHomEquiv_natural, id_comp]

/-- Uncurrying the composition through `assocHom` yields `(φ_f ⊗ₘ φ_g) ≫ sHomComp X Y Z`. -/
private lemma tensorAdjEquiv_assocHom_comp {X Y Z : C} (K L : SSet.{v})
    (f' : (T.tensor.obj X).obj K ⟶ Y) (g' : (T.tensor.obj Y).obj L ⟶ Z) :
    T.tensorAdjEquiv X (K ⊗ L) Z (T.assocHom X K L ≫ (T.tensor.map f').app L ≫ g') =
      (T.tensorAdjEquiv X K Y f' ⊗ₘ T.tensorAdjEquiv Y L Z g') ≫ sHomComp X Y Z := by
  rw [assocHom_comp, tensorAdjEquiv_assocHomEquiv]
  have h1 : T.tensorAdjEquiv ((T.tensor.obj X).obj K) L Z ((T.tensor.map f').app L ≫ g') ≫
        (T.homIso X K Z).hom =
      (T.tensorAdjEquiv Y L Z g' ≫ (λ_ (sHom Y Z)).inv ≫
        (eHomEquiv SSet (T.tensorAdjEquiv X K Y f') ▷ sHom Y Z)) ≫ postComp K X Y Z := by
    rw [tensorAdjEquiv_natural_left, assoc]
    dsimp [eHomWhiskerRight, SimplicialTensoring.tensorAdjEquiv]
    rw [assoc, assoc, T.homIso_natural_right]
    simp only [Iso.homCongr_apply, Iso.refl_inv, id_comp, Equiv.apply_symm_apply,
      ← comp_whiskerRight_assoc, assoc]
  refine (congrArg (MonoidalClosed.uncurry (Y := L) (A := K) (X := sHom X Z)) h1).trans ?_
  refine (uncurry_comp_postComp _).trans ?_
  ext M ⟨k, l⟩
  rfl

private lemma main_proof :
    ∀ (C : Type u) [Category.{v} C] [SimplicialCategory C]
      (T : SimplicialTensoring C) (X Y Z : C) (n : ℕ)
      (f : sHom X Y _⦋n⦌) (g : sHom Y Z _⦋n⦌),
      T.diamondComp n f g = (sHomComp X Y Z).app (op ⦋n⦌) (f, g) := by
  intro C _ _ T X Y Z n f g
  dsimp [SimplicialTensoring.diamondComp, SimplicialTensoring.simplexEquiv]
  rw [tensorAdjEquiv_natural_middle, tensorAdjEquiv_assocHom_comp]
  have hfg : ∀ (a : Δ[n] ⟶ sHom X Y) (b : Δ[n] ⟶ sHom Y Z),
      SSet.yonedaEquiv (lift (𝟙 Δ[n]) (𝟙 Δ[n]) ≫ (a ⊗ₘ b) ≫ sHomComp X Y Z) =
        (sHomComp X Y Z).app (op ⦋n⦌) (SSet.yonedaEquiv a, SSet.yonedaEquiv b) :=
    fun _ _ => rfl
  rw [hfg, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end OMA_mo_281511_proof

theorem OMA.solution : type_of% @OMA.S_mo_281511.main :=
  @OMA_mo_281511_proof.main_proof
