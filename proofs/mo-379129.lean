import OMAStatements.S_mo_379129

universe u v w

namespace OMA.S_mo_379129

open CategoryTheory CategoryTheory.Bicategory Opposite

variable {C : Type u} [Category.{v} C]

private theorem localSurj (J : GrothendieckTopology C)
    {F G : StackDiagram C} (η : F.StrongTrans G) (hη : GerbeMorphism J η) :
    Presheaf.IsLocallySurjective J (classesMap η) := by
  constructor
  intro U q
  refine Quotient.inductionOn q (fun y => ?_)
  obtain ⟨R, hR, hlift⟩ := hη.1 U y
  apply J.superset_covering _ hR
  intro V i hi
  obtain ⟨x, ⟨e⟩⟩ := hlift i hi
  exact ⟨⟦x⟧, Quotient.sound ⟨e⟩⟩

private theorem localInj (J : GrothendieckTopology C)
    {F G : StackDiagram C} (η : F.StrongTrans G) (hη : GerbeMorphism J η) :
    Presheaf.IsLocallyInjective J (classesMap η) := by
  constructor
  intro U q r
  refine Quotient.inductionOn₂ q r (fun x y he => ?_)
  have he' : (⟦(applyStackMap η U).obj x⟧ : (classes G).obj U) =
      ⟦(applyStackMap η U).obj y⟧ := he
  obtain ⟨e⟩ := Quotient.exact he'
  obtain ⟨R, hR, hlift⟩ := hη.2 U.unop x y e
  apply J.superset_covering _ hR
  intro V i hi
  obtain ⟨a, _⟩ := hlift i hi
  exact Quotient.sound ⟨a⟩

private theorem discrete2_ext {D : Cat.{w, w}} {T : Type w}
    {f g : D ⟶ Cat.of (Discrete T)} (α β : f ⟶ g) : α = β := by
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  exact @Subsingleton.elim _
    (Discrete.instSubsingletonDiscreteHom
      (f.toFunctor.obj x : Discrete T) (g.toFunctor.obj x : Discrete T)) _ _

private def fromDiscrete {F : StackDiagram C} {P : Cᵒᵖ ⥤ Type (max u v)}
    (t : F.StrongTrans (discreteDiagram P)) : classes F ⟶ P where
  app U := ↾(Quotient.lift (fun x : Fiber F U => ((applyStackMap t U).obj x).as)
    (fun _ _ ⟨e⟩ => Discrete.eq_of_hom ((applyStackMap t U).map e.hom)))
  naturality U V i := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    exact Discrete.eq_of_hom (restrictComparison t i x).hom

private def toDiscreteApp {F : StackDiagram C} {P : Cᵒᵖ ⥤ Type (max u v)}
    [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)] (t : classes F ⟶ P) (U : Cᵒᵖ) :
    Fiber F U ⥤ Discrete (P.obj U) where
  obj x := Discrete.mk (t.app U ⟦x⟧)
  map e := Discrete.eqToHom (congrArg (t.app U) (Quotient.sound ⟨asIso e⟩))
  map_id := by intros; apply Subsingleton.elim
  map_comp := by intros; apply Subsingleton.elim

private def toDiscrete {F : StackDiagram C} {P : Cᵒᵖ ⥤ Type (max u v)}
    [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)]
    (t : classes F ⟶ P) : F.StrongTrans (discreteDiagram P) where
  app U := (toDiscreteApp t U.as).toCatHom
  naturality {U V} i := by
    obtain ⟨U⟩ := U
    obtain ⟨V⟩ := V
    obtain ⟨i⟩ := i
    change (restrict F i ⋙ toDiscreteApp t V).toCatHom ≅
      (toDiscreteApp t U ⋙ (typeToCat.map (P.map i)).toFunctor).toCatHom
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => Discrete.eqToIso ?_) ?_)
    · exact ConcreteCategory.congr_hom (t.naturality i) (⟦x⟧ : (classes F).obj U)
    · intros; apply Subsingleton.elim
  naturality_naturality := by intros; apply discrete2_ext
  naturality_id := by intros; apply discrete2_ext
  naturality_comp := by intros; apply discrete2_ext

private theorem strong_ext {F : StackDiagram C} {P : Cᵒᵖ ⥤ Type (max u v)}
    {t r : F.StrongTrans (discreteDiagram P)} (h : t.app = r.app) : t = r := by
  cases t with
  | mk a b _ _ _ =>
    cases r with
    | mk c d _ _ _ =>
      dsimp only at h
      subst c
      have e : @b = @d := by
        funext U V i
        apply Iso.ext
        exact discrete2_ext _ _
      cases e
      rfl

private def discreteEquiv (F : StackDiagram C) (P : Cᵒᵖ ⥤ Type (max u v))
    [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)] :
    F.StrongTrans (discreteDiagram P) ≃ (classes F ⟶ P) where
  toFun := fromDiscrete
  invFun := toDiscrete
  left_inv t := by
    apply strong_ext
    funext U
    apply Cat.Hom.ext
    change toDiscreteApp (fromDiscrete t) U.as = (t.app U).toFunctor
    exact CategoryTheory.Functor.ext (fun x => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv t := by
    apply CategoryTheory.NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    rfl

private theorem fromDiscrete_comp {F G : StackDiagram C} {P : Cᵒᵖ ⥤ Type (max u v)}
    (η : F.StrongTrans G) (t : G.StrongTrans (discreteDiagram P)) :
    fromDiscrete (η.vcomp t) = classesMap η ≫ fromDiscrete t := by
  apply CategoryTheory.NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q (fun x => ?_)
  rfl

theorem result (J : GrothendieckTopology C) (F G : StackDiagram C)
    [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)] [∀ U : Cᵒᵖ, IsGroupoid (Fiber G U)]
    (η : F.StrongTrans G) (hη : GerbeMorphism J η) : type_of% (main J F G η hη) := by
  have := localSurj J η hη
  have := localInj J η hη
  have hw : J.W (classesMap η) := GrothendieckTopology.W_of_isLocallyBijective J (classesMap η)
  refine ⟨?_, fun Z => hw Z.obj Z.property, ?_⟩
  · intro Z
    have h := ((discreteEquiv F Z.obj).symm.bijective.comp (hw Z.obj Z.property)).comp
      (discreteEquiv G Z.obj).bijective
    convert h using 1
    funext t
    apply (discreteEquiv F Z.obj).injective
    change fromDiscrete (η.vcomp t) = _
    rw [fromDiscrete_comp]
    exact ((discreteEquiv F Z.obj).apply_symm_apply _).symm
  · intro Y Z p hp
    simpa only [Function.comp_def, Category.assoc] using (hw Z.obj Z.property).comp hp

end OMA.S_mo_379129

theorem OMA.solution : type_of% @OMA.S_mo_379129.main := OMA.S_mo_379129.result
