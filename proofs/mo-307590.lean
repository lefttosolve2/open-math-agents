import OMAStatements.S_mo_307590

/-
Crux, in every universe u: for every a b : ℝ and h : a ≤ b, let
p : strip.{u} a b be the point (a, 0). For every open neighborhood U
of p in strip a b, there exists an open neighborhood V of
stripAddition a b p in realLine such that for every q : strip.{u} a b,
if stripAddition a b q ∈ V then q ∈ U.
-/

open OMA.S_mo_307590 CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

universe u

noncomputable section

private def stripEndpoint (a b : ℝ) (h : a ≤ b) : strip.{u} a b :=
  ULift.up ⟨(a, 0), ⟨⟨le_rfl, h⟩, by simp⟩⟩

private theorem stripEndpoint_nhds (a b : ℝ) (h : a ≤ b)
    (U : OpenNhds (stripEndpoint.{u} a b h)) :
    ∃ V : OpenNhds (stripAddition a b (stripEndpoint.{u} a b h)),
      (OpenNhds.map (stripAddition a b) (stripEndpoint.{u} a b h)).obj V ≤ U := by
  let g : strip.{u} a b → ℝ × ℝ := fun p => p.down.val
  have hg : IsInducing g :=
    IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨W, hW, hWU⟩ := hg.isOpen_iff.mp U.1.isOpen
  have ha : (a, 0) ∈ W := by
    change stripEndpoint a b h ∈ g ⁻¹' W
    rw [hWU]
    exact U.2
  -- Since both x - a and y are nonnegative, their sum bounds each coordinate.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (a, 0) ha
  let V : Opens realLine.{u} :=
    ⟨ULift.down ⁻¹' Set.Iio (a + ε), isOpen_Iio.preimage continuous_uliftDown⟩
  have hV : stripAddition a b (stripEndpoint.{u} a b h) ∈ V := by
    change a + 0 < a + ε
    linarith
  refine ⟨⟨V, hV⟩, ?_⟩
  intro p hp
  change p.down.val.1 + p.down.val.2 < a + ε at hp
  have hx : a ≤ p.down.val.1 := p.down.property.1.1
  have hy : 0 ≤ p.down.val.2 := p.down.property.2
  have hpW : g p ∈ W := hball (by
    change dist p.down.val (a, 0) < ε
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr hx)]
    constructor <;> linarith)
  change p ∈ (U.1 : Set (strip.{u} a b))
  rw [← hWU]
  exact hpW

private theorem stripNhds_initial (a b : ℝ) (h : a ≤ b) :
    (OpenNhds.map (stripAddition a b) (stripEndpoint.{u} a b h)).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro U
    obtain ⟨V, hV⟩ := stripEndpoint_nhds a b h U
    exact ⟨V, ⟨homOfLE hV⟩⟩
  · intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

private abbrev moduleStalk (k : Type u) [Field k] {X : TopCat.{u}} (x : X) :
    ModuleSheaf k X ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

private theorem stalkPushforward_isIso_of_initial {X Y : TopCat.{u}}
    (k : Type u) [Field k] (f : X ⟶ Y) (x : X)
    [(OpenNhds.map f x).Initial] (F : X.Presheaf (ModuleCat.{u} k)) :
    IsIso (F.stalkPushforward _ f x) := by
  convert!
    (Functor.Final.colimitIso (OpenNhds.map f x).op ((OpenNhds.inclusion x).op ⋙ F)).isIso_hom
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦
    (TopCat.Presheaf.stalkPushforward_germ _ f F _ x hU).trans ?_
  symm
  exact colimit.ι_pre ((OpenNhds.inclusion x).op ⋙ F) (OpenNhds.map f x).op _

private def pushforwardStalkIso {X Y : TopCat.{u}} (k : Type u) [Field k]
    (f : X ⟶ Y) (x : X) [(OpenNhds.map f x).Initial] :
    TopCat.Sheaf.pushforward (ModuleCat.{u} k) f ⋙ moduleStalk k (f x) ≅ moduleStalk k x :=
  NatIso.ofComponents (fun F => by
    let m := TopCat.Presheaf.stalkPushforward (ModuleCat.{u} k) f F.obj x
    exact @asIso (ModuleCat.{u} k) _ _ _ m (stalkPushforward_isIso_of_initial k f x F.obj)) (fun {F G} m => by
    change
      (TopCat.Presheaf.stalkFunctor _ (f x)).map ((TopCat.Presheaf.pushforward _ f).map m.hom) ≫
        TopCat.Presheaf.stalkPushforward _ f G.obj x =
      TopCat.Presheaf.stalkPushforward _ f F.obj x ≫ (TopCat.Presheaf.stalkFunctor _ x).map m.hom
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    let V := (Opens.map f).obj U
    let m' := (TopCat.Presheaf.pushforward (ModuleCat.{u} k) f).map m.hom
    let g := TopCat.Presheaf.stalkPushforward (ModuleCat.{u} k) f G.obj x
    let s := (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map m.hom
    have h₁ := TopCat.Presheaf.stalkFunctor_map_germ_assoc U (f x) hU m' g
    have h₂ := congrArg (fun t => m'.app (op U) ≫ t)
      (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{u} k) f G.obj U x hU)
    have h₃ := TopCat.Presheaf.stalkFunctor_map_germ V x hU m.hom
    have h₄ := TopCat.Presheaf.stalkPushforward_germ_assoc (ModuleCat.{u} k) f F.obj U x hU s
    exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃.symm h₄.symm)))

private def constantStalkIso (k : Type u) [Field k] {X : TopCat.{u}} (x : X) :
    (moduleStalk k x).obj (constantCoefficients k X) ≅ ModuleCat.of k k := by
  classical
  let J := Opens.grothendieckTopology X
  let M := ModuleCat.{u} k
  let A := ModuleCat.of k k
  let P := (Functor.const (Opens X)ᵒᵖ).obj A
  -- Both stalk functors are left adjoint to the underlying skyscraper presheaf.
  let i := ((sheafificationAdjunction J M).comp
      (stalkSkyscraperSheafAdjunction (C := M) x)).leftAdjointUniq
      (skyscraperSheafForgetAdjunction (C := M) x)
  refine i.app P ≪≫ ?_
  change colimit ((OpenNhds.inclusion x).op ⋙ P) ≅ A
  refine HasColimit.isoOfNatIso
    ((Functor.constCompWhiskeringLeftIso (OpenNhds x)ᵒᵖ (OpenNhds.inclusion x).op).app A) ≪≫ ?_
  exact (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ A)

private theorem pushforwardHomology_stalk_isZero {X Y : TopCat.{u}}
    (k : Type u) [Field k] (f : X ⟶ Y) (x : X)
    [(OpenNhds.map f x).Initial]
    (K : CochainComplex (ModuleSheaf k X) ℤ) (n : ℤ) (h : K.ExactAt n) :
    IsZero ((moduleStalk k (f x)).obj
      (((TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K |>.homology n)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{u} k) f
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let S := moduleStalk k (f x)
  let i := pushforwardStalkIso k f x
  letI : (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f ⋙ moduleStalk k (f x)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso i.symm
  have hS : ((K.sc n).map (moduleStalk k x)).Exact := h.map _
  have hL : ((L.sc n).map S).Exact := by
    change ((K.sc n).map (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f ⋙ moduleStalk k (f x))).Exact
    exact ShortComplex.exact_of_iso ((K.sc n).mapNatIso i).symm hS
  exact ((ShortComplex.exact_iff_isZero_homology _).mp hL).of_iso
    ((L.sc n).mapHomologyIso (moduleStalk k (f x))).symm

private theorem convolutionStalk_isZero (k : Type u) [Field k] (a b : ℝ) (h : a ≤ b) :
    IsZero ((moduleStalk k (ULift.up a : realLine.{u})).obj
      ((DerivedCategory.homologyFunctor (ModuleSheaf k realLine.{u}) 1).obj
        (convolution k a b))) := by
  let p := stripEndpoint.{u} a b h
  let f := stripAddition.{u} a b
  let K := (injectiveResolution (stripSheaf.{u} k a b)).cochainComplex
  let L := ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  -- The extended injective resolution is exact in every positive degree.
  letI : (OpenNhds.map f p).Initial := stripNhds_initial a b h
  have hK : K.ExactAt 1 := CochainComplex.exactAt_of_isLE K 0 1
  have hp : f p = (ULift.up a : realLine.{u}) := by
    change ULift.up (a + 0) = ULift.up a
    rw [add_zero]
  rw [← hp]
  exact (pushforwardHomology_stalk_isZero k f p K 1 hK).of_iso
    ((moduleStalk k (f p)).mapIso
      ((DerivedCategory.homologyFunctorFactors (ModuleSheaf k realLine.{u}) 1).app L))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307590.main) := by
  intro h
  let k := ULift ℚ
  let a : ℝ := 0
  let b : ℝ := 1
  have hab : a < b := zero_lt_one
  obtain ⟨e⟩ := h k a b hab
  let y : realLine := ULift.up a
  let x : closedRay a := ⟨y, le_rfl⟩
  let H := DerivedCategory.homologyFunctor (ModuleSheaf k realLine) 1
  let S := moduleStalk k y
  have hind : IsInducing (rayInclusion a : closedRay a ⟶ realLine) :=
    IsInducing.subtypeVal
  letI : (OpenNhds.map (rayInclusion a) x).Initial :=
    Functor.initial_of_adjunction (hind.adjunctionNhds x)
  let i : S.obj (closedRaySheaf k a) ≅ ModuleCat.of k k :=
    (pushforwardStalkIso k (rayInclusion a) x).app _ ≪≫ constantStalkIso k x
  let j := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleSheaf k realLine) 1).app (closedRaySheaf k a)
  have hzero := (convolutionStalk_isZero k a b hab.le).of_iso
    ((H ⋙ S).mapIso e ≪≫ S.mapIso j ≪≫ i).symm
  haveI : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp hzero
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)
