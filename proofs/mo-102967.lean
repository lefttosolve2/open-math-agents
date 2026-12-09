import OMAStatements.S_mo_102967

open CategoryTheory CategoryTheory.Limits Opposite

private abbrev G := FGModuleCat.{0} ℤ
private abbrev zObj : G := FGModuleCat.of ℤ ℤ
private abbrev trivialModule : G := FGModuleCat.of ℤ PUnit

private theorem trivialIsZero : IsZero trivialModule where
  unique_to _ := ⟨⟨⟨0⟩, fun f => by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]⟩⟩
  unique_from _ := ⟨⟨⟨0⟩, fun f => by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _⟩⟩

private def scale (n : ℕ) : zObj ⟶ zObj :=
  FGModuleCat.ofHom ((2 ^ n : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def tower : ℕᵒᵖ ⥤ G where
  obj _ := zObj
  map {i j} _ := scale (i.unop - j.unop)
  map_id i := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 2 ^ (i.unop - i.unop) * x = x
    simp
  map_comp {i j k} f g := by
    have hij := leOfHom f.unop
    have hjk := leOfHom g.unop
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 2 ^ (i.unop - k.unop) * x =
      2 ^ (j.unop - k.unop) * (2 ^ (i.unop - j.unop) * x)
    rw [show i.unop - k.unop = (j.unop - k.unop) + (i.unop - j.unop) by omega,
      pow_add, mul_assoc]

private def zeroCone : Cone tower where
  pt := trivialModule
  π := { app := fun _ => 0, naturality := by simp }

private theorem cone_leg_eq_zero (s : Cone tower) (i : ℕ) : s.π.app (op i) = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let leg (j : ℕ) : s.pt ⟶ zObj := s.π.app (op j)
  let a : ℤ := (leg i).hom.hom x
  change a = 0
  by_contra ha
  let n := a.natAbs
  have hw := s.w (homOfLE (Nat.le_add_right i n)).op
  change leg (i + n) ≫ scale (i + n - i) = leg i at hw
  have h : a = 2 ^ n * (leg (i + n)).hom.hom x := by
    have hc := congrArg (fun f : s.pt ⟶ zObj => f.hom.hom x) hw
    change 2 ^ (i + n - i) * (leg (i + n)).hom.hom x = a at hc
    simpa using hc.symm
  have hd : (2 : ℤ) ^ n ∣ a := ⟨_, h⟩
  have hd' : (2 : ℕ) ^ n ∣ a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt (Nat.lt_two_pow_self (n := n)))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')

private def zeroConeLimit : IsLimit zeroCone where
  lift _ := 0
  fac s i := by
    change (0 : s.pt ⟶ trivialModule) ≫ 0 = s.π.app i
    rw [zero_comp]
    exact (cone_leg_eq_zero s i.unop).symm
  uniq s m _ := trivialIsZero.eq_of_tgt m 0

open Functor

private theorem ind_maps_ne {C : Type} [SmallCategory C] (D : ℕ ⥤ C)
    (f g : D.obj 0 ⟶ D.obj 0)
    (hne : ∀ (j : ℕ) (u : 0 ⟶ j), f ≫ D.map u ≠ g ≫ D.map u) :
    Ind.yoneda.map f ≫ colimit.ι (D ⋙ Ind.yoneda) 0 ≠
      Ind.yoneda.map g ≫ colimit.ι (D ⋙ Ind.yoneda) 0 := by
  let Y := Ind.yoneda (C := C)
  let I := Ind.inclusion C
  let e := Ind.yonedaCompInclusion (C := C)
  let E := D ⋙ Y
  let c := colimit.cocone E
  let iso : E ⋙ I ≅ D ⋙ yoneda := Functor.associator D Y I ≪≫ isoWhiskerLeft D e
  let c' := (Cocone.precompose iso.inv).obj (I.mapCocone c)
  have hc' : IsColimit c' :=
    (IsColimit.precomposeInvEquiv iso _).symm (isColimitOfPreserves I (colimit.isColimit E))
  intro h
  change Y.map f ≫ c.ι.app 0 = Y.map g ≫ c.ι.app 0 at h
  have hn (k : D.obj 0 ⟶ D.obj 0) :
      yoneda.map k ≫ c'.ι.app 0 = e.inv.app (D.obj 0) ≫ I.map (Y.map k ≫ c.ι.app 0) := by
    change yoneda.map k ≫ (e.inv.app (D.obj 0) ≫ I.map (c.ι.app 0)) = _
    rw [← Category.assoc, e.inv.naturality k, Category.assoc, I.map_comp]
    rfl
  have hh : yoneda.map f ≫ c'.ι.app 0 = yoneda.map g ≫ c'.ι.app 0 := by
    rw [hn, hn, h]
  let ev := (evaluation Cᵒᵖ (Type)).obj (op (D.obj 0))
  have hv := isColimitOfPreserves ev hc'
  have hval : (ev.mapCocone c').ι.app 0 f = (ev.mapCocone c').ι.app 0 g := by
    simpa [ev] using ConcreteCategory.congr_hom (NatTrans.congr_app hh (op (D.obj 0))) (𝟙 (D.obj 0))
  obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hv f g).mp hval
  exact hne j u hu


theorem OMA.solution : type_of% @OMA.S_mo_102967.main := by
  let C := SmallModel.{0} G
  let e := equivSmallModel.{0} G
  let : HasFiniteLimits C :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : HasFiniteColimits C :=
    ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, ?_⟩
  rintro U ⟨hU⟩ preserves faithful
  let Y := Ind.yoneda (C := C)
  let Yop := Ind.yoneda (C := Cᵒᵖ)
  let D := tower ⋙ e.functor
  let E := D.rightOp ⋙ Yop
  let c := (colimit.cocone E).op
  let := preserves ℕᵒᵖ
  have hc : IsLimit c := (colimit.isColimit E).op
  let iso : E.op ⋙ U ≅ D ⋙ Y :=
    Functor.associator D Yop.rightOp U ≪≫ isoWhiskerLeft D hU
  have hUc := (IsLimit.postcomposeHomEquiv iso (U.mapCone c)).symm (isLimitOfPreserves U hc)
  have hLimit : IsLimit (Y.mapCone (e.functor.mapCone zeroCone)) :=
    isLimitOfPreserves Y (isLimitOfPreserves e.functor zeroConeLimit)
  have hi : IsInitial (Y.obj (e.functor.obj trivialModule)) :=
    IsInitial.isInitialObj Y _ (IsInitial.isInitialObj e.functor _ trivialIsZero.isInitial)
  have hInitial : IsInitial (U.obj c.pt) :=
    hi.ofIso (hUc.conePointUniqueUpToIso hLimit).symm
  let f : D.rightOp.obj 0 ⟶ D.rightOp.obj 0 := 𝟙 _
  let g : D.rightOp.obj 0 ⟶ D.rightOp.obj 0 := (e.functor.map (0 : zObj ⟶ zObj)).op
  have hne : ∀ (j : ℕ) (u : 0 ⟶ j), f ≫ D.rightOp.map u ≠ g ≫ D.rightOp.map u := by
    intro j u heq
    have h' : e.functor.map (scale j) =
        e.functor.map (scale j ≫ (0 : zObj ⟶ zObj)) := by
      have hu := congrArg Quiver.Hom.unop heq
      change e.functor.map (scale (j - 0)) ≫ 𝟙 _ =
        e.functor.map (scale (j - 0)) ≫ e.functor.map (0 : zObj ⟶ zObj) at hu
      simpa only [Nat.sub_zero, Category.comp_id, Functor.map_comp] using hu
    have hz := e.functor.map_injective h'
    have hpow := congrArg (fun k : zObj ⟶ zObj => k.hom.hom (1 : ℤ)) hz
    change (2 : ℤ) ^ j * 1 = (0 : zObj ⟶ zObj).hom.hom (2 ^ j * 1) at hpow
    simp at hpow
  have hDiff := ind_maps_ne D.rightOp f g hne
  let p := Yop.map f ≫ colimit.ι E 0
  let q := Yop.map g ≫ colimit.ι E 0
  exact hDiff (Quiver.Hom.op_inj (U.map_injective (hInitial.hom_ext (U.map p.op) (U.map q.op))))
