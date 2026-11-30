import OMAStatements.S_mo_282119

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

private abbrev Models (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory
    (fun F : FintypeCat.{0}ᵒᵖ ⥤ C => PreservesFiniteLimits F)

private def singleton : FintypeCat.{0}ᵒᵖ := op (FintypeCat.of PUnit)

private def point {I : FintypeCat.{0}ᵒᵖ} (i : I.unop) : I ⟶ singleton :=
  (FintypeCat.homMk (fun _ : PUnit => i)).op

private lemma point_naturality {I J : FintypeCat.{0}ᵒᵖ} (f : I ⟶ J) (j : J.unop) :
    f ≫ point j = point (f.unop j) := by
  apply Quiver.Hom.unop_inj
  ext k
  rfl

private def pointsLimit (I : FintypeCat.{0}ᵒᵖ) :
    IsLimit (Fan.mk (f := fun _ : I.unop => singleton) I point) := by
  refine Fan.IsLimit.mk _ (fun s =>
    (FintypeCat.homMk (fun i => (s.proj i).unop PUnit.unit)).op) ?_ ?_
  · intro s i
    apply Quiver.Hom.unop_inj
    ext k
    cases k
    rfl
  · intro s f hf
    apply Quiver.Hom.unop_inj
    ext i
    have H := congrArg (fun g : s.pt ⟶ singleton => g.unop PUnit.unit) (hf i)
    exact H

variable {C : Type u} [Category.{v} C]

private noncomputable def modelLimit (F : Models C) (I : FintypeCat.{0}ᵒᵖ) :
    IsLimit (Fan.mk (f := fun _ : I.unop => F.obj.obj singleton) (F.obj.obj I)
      (fun i => F.obj.map (point i))) := by
  letI : PreservesFiniteLimits F.obj := F.property
  exact (Fan.isLimitMapConeEquiv F.obj (fun _ : I.unop => singleton)
    (Fan.mk I point)).1 (isLimitOfPreserves F.obj (pointsLimit I))

private def evaluate : Models C ⥤ C where
  obj F := F.obj.obj singleton
  map f := f.hom.app singleton

private noncomputable def liftAt {F G : Models C}
    (f : F.obj.obj singleton ⟶ G.obj.obj singleton) (I : FintypeCat.{0}ᵒᵖ) :
    F.obj.obj I ⟶ G.obj.obj I :=
  Fan.IsLimit.lift (modelLimit G I) (fun i => F.obj.map (point i) ≫ f)

private lemma liftAt_point {F G : Models C}
    (f : F.obj.obj singleton ⟶ G.obj.obj singleton) (I : FintypeCat.{0}ᵒᵖ) (i : I.unop) :
    liftAt f I ≫ G.obj.map (point i) = F.obj.map (point i) ≫ f :=
  Fan.IsLimit.fac (modelLimit G I) _ i

private noncomputable def liftHom {F G : Models C}
    (f : F.obj.obj singleton ⟶ G.obj.obj singleton) : F.obj ⟶ G.obj where
  app I := liftAt f I
  naturality {I J} g := by
    apply Fan.IsLimit.hom_ext (modelLimit G J)
    intro j
    change (F.obj.map g ≫ liftAt f J) ≫ G.obj.map (point j) =
      (liftAt f I ≫ G.obj.map g) ≫ G.obj.map (point j)
    simp only [Category.assoc, liftAt_point, ← Functor.map_comp, point_naturality]
    rw [← Category.assoc, ← Functor.map_comp, point_naturality]

private lemma point_unit : point (I := singleton) PUnit.unit = 𝟙 singleton := by
  apply Quiver.Hom.unop_inj
  ext k
  cases k
  rfl

private noncomputable def evaluateFullyFaithful : (evaluate (C := C)).FullyFaithful where
  preimage f := ObjectProperty.homMk (liftHom f)
  map_preimage {F G} f := by
    change F.obj.obj singleton ⟶ G.obj.obj singleton at f
    have h := liftAt_point f singleton PUnit.unit
    rw [point_unit, F.obj.map_id, G.obj.map_id, Category.comp_id, Category.id_comp] at h
    exact h
  preimage_map {F G} η := by
    apply ObjectProperty.hom_ext
    ext I
    apply Fan.IsLimit.hom_ext (modelLimit G I)
    intro i
    change liftAt (η.hom.app singleton) I ≫ G.obj.map (point i) =
      η.hom.app I ≫ G.obj.map (point i)
    rw [liftAt_point, η.hom.naturality]

variable [HasFiniteLimits C]

private noncomputable def powers (X : C) : FintypeCat.{0}ᵒᵖ ⥤ C where
  obj I := ∏ᶜ fun _ : I.unop => X
  map {I J} f := Pi.lift fun j : J.unop => Pi.π (fun _ : I.unop => X) (f.unop j)
  map_id I := by
    apply Pi.hom_ext
    intro i
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro i
    simp

private noncomputable def powerHomIso (X : C) (Y : Cᵒᵖ) :
    powers X ⋙ coyoneda.obj Y ≅
      (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op ⋙
        yoneda.obj (Y.unop ⟶ X) := by
  refine NatIso.ofComponents (fun I => ?_) ?_
  · change (Y.unop ⟶ ∏ᶜ fun _ : I.unop => X) ≅
      (ULift.{v} (I.unop : Type) ⟶ (Y.unop ⟶ X))
    apply Equiv.toIso
    exact
      { toFun := fun f => TypeCat.ofHom fun i => f ≫ Pi.π (fun _ : I.unop => X) i.down
        invFun := fun f => Pi.lift fun i : I.unop => f ⟨i⟩
        left_inv := by intro f; apply Pi.hom_ext; intro i; simp
        right_inv := by intro f; ext i; simp }
  · intro I J f
    apply ConcreteCategory.hom_ext
    intro g
    apply ConcreteCategory.hom_ext
    intro j
    change (Y.unop ⟶ ∏ᶜ fun _ : I.unop => X) at g
    change ULift.{v} (J.unop : Type) at j
    change (g ≫ Pi.lift (fun i : J.unop => Pi.π (fun _ : I.unop => X) (f.unop i))) ≫
        Pi.π (fun _ : J.unop => X) j.down =
      g ≫ Pi.π (fun _ : I.unop => X) (f.unop j.down)
    rw [Category.assoc, Pi.lift_π]

private lemma powersPreserves (X : C) : PreservesFiniteLimits (powers X) := by
  have h (Y : Cᵒᵖ) : PreservesFiniteLimits (powers X ⋙ coyoneda.obj Y) := by
    let : PreservesFiniteLimits (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op :=
      preservesFiniteLimits_op _
    exact preservesFiniteLimits_of_natIso (powerHomIso X Y).symm
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨coyonedaJointlyReflectsLimits _ _ (fun Y => ?_)⟩
  letI := h Y
  exact isLimitOfPreserves (powers X ⋙ coyoneda.obj Y) hc

theorem OMA.solution : type_of% @OMA.S_mo_282119.main := by
  intro C _ _
  let : Unique (singleton.unop : Type) := (inferInstance : Unique PUnit)
  let hfull := (evaluateFullyFaithful (C := C)).full
  let hfaithful := (evaluateFullyFaithful (C := C)).faithful
  let hsurj : (evaluate (C := C)).EssSurj :=
    ⟨fun X => ⟨⟨powers X, powersPreserves X⟩, ⟨Limits.productUniqueIso _⟩⟩⟩
  let : (evaluate (C := C)).IsEquivalence := ⟨hfaithful, hfull, hsurj⟩
  exact ⟨(evaluate (C := C)).asEquivalence⟩
