import OMAStatements.S_mo_357196

-- Crux (in every universe u):
-- ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) (M : Y.Modules),
--   IsVectorBundle M → IsVectorBundle ((Scheme.Modules.pullback f).obj M).

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_357196
open Scheme.Modules hiding pullback

universe u

private noncomputable def pullbackFree {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I := by
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  letI : (TopologicalSpace.Opens.map f.base).Final := by
    unfold TopologicalSpace.Opens.map
    infer_instance
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

private noncomputable def pullbackTrivialization {X Y : Scheme.{u}} {U : Y.Opens}
    {f : X ⟶ Y} (g : X ⟶ U.toScheme) (hg : f = g ≫ U.ι)
    {M : Y.Modules} {I : Type u}
    (e : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I) :
    (Scheme.Modules.pullback f).obj M ≅ SheafOfModules.free (R := X.ringCatSheaf) I :=
  (pullbackCongr hg).app M ≪≫ (pullbackComp g U.ι).symm.app M ≪≫
    (Scheme.Modules.pullback g).mapIso ((restrictFunctorIsoPullback U.ι).symm.app M ≪≫ e) ≪≫
    pullbackFree g I

private theorem vectorBundle_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (hM : IsVectorBundle M) :
    IsVectorBundle ((Scheme.Modules.pullback f).obj M) := by
  intro x
  obtain ⟨U, r, hx, ⟨e⟩⟩ := hM (f x)
  let W := f ⁻¹ᵁ U
  let g := f.resLE U W le_rfl
  refine ⟨W, r, hx, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback W.ι).app ((Scheme.Modules.pullback f).obj M) ≪≫
    (pullbackComp W.ι f).app M ≪≫
    pullbackTrivialization g (f.resLE_comp_ι (U := U) (V := W) le_rfl).symm e

private noncomputable def pullbackBiprod {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (M ⊞ N) ≅
      (Scheme.Modules.pullback f).obj M ⊞ (Scheme.Modules.pullback f).obj N := by
  letI : PreservesBinaryBiproducts (Scheme.Modules.pullback f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact (Scheme.Modules.pullback f).mapBiprod M N

private theorem vectorBundle_biprod {X : Scheme.{u}} {M N : X.Modules}
    (hM : IsVectorBundle M) (hN : IsVectorBundle N) :
    IsVectorBundle (M ⊞ N) := by
  intro x
  obtain ⟨U, r, hxU, ⟨eM⟩⟩ := hM x
  obtain ⟨U', r', hxU', ⟨eN⟩⟩ := hN x
  let W := U ⊓ U'
  let I := ULift.{u} (Fin r)
  let J := ULift.{u} (Fin r')
  let basisEquiv : I ⊕ J ≃ ULift.{u} (Fin (r + r')) :=
    (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)
  have hWU : W ≤ U := inf_le_left
  have hWU' : W ≤ U' := inf_le_right
  let A : W.toScheme.Modules := SheafOfModules.free I
  let B : W.toScheme.Modules := SheafOfModules.free J
  let eA : (Scheme.Modules.pullback W.ι).obj M ≅ A :=
    pullbackTrivialization (X.homOfLE hWU) (X.homOfLE_ι hWU).symm eM
  let eB : (Scheme.Modules.pullback W.ι).obj N ≅ B :=
    pullbackTrivialization (X.homOfLE hWU') (X.homOfLE_ι hWU').symm eN
  refine ⟨W, r + r', ⟨hxU, hxU'⟩, ⟨?_⟩⟩
  refine (restrictFunctorIsoPullback W.ι).app (M ⊞ N) ≪≫
    pullbackBiprod W.ι M N ≪≫
    biprod.mapIso eA eB ≪≫ ?_
  exact biprod.isoCoprod A B ≪≫ SheafOfModules.freeSumIso I J ≪≫
    (SheafOfModules.freeFunctor (R := W.toScheme.ringCatSheaf)).mapIso basisEquiv.toIso

private noncomputable abbrev lineProjection (X : Scheme.{u}) : AffineLine X ⟶ X :=
  AffineLine X ↘ X

private noncomputable def contract (X : Scheme.{u}) (reverse : Bool) :
    AffineLine (AffineLine X) ⟶ AffineLine X :=
  AffineSpace.homOfVector (lineProjection (AffineLine X) ≫ lineProjection X)
    (fun i : ULift.{u} (Fin 1) ↦
      (if reverse then AffineSpace.coord (AffineLine X) i
       else 1 - AffineSpace.coord (AffineLine X) i) *
        (lineProjection (AffineLine X)).appTop (AffineSpace.coord X i))

private theorem endpoint_projection (X : Scheme.{u}) (e : ℕ) :
    endpoint X e ≫ lineProjection X = 𝟙 X :=
  AffineSpace.homOfVector_over _ _

private theorem endpoint_coord (X : Scheme.{u}) (e : ℕ) (i : ULift.{u} (Fin 1)) :
    (endpoint X e).appTop (AffineSpace.coord X i) = e :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Γ(Z, ⊤)) : (f ≫ g).appTop a = f.appTop (g.appTop a) :=
  rfl

private theorem endpoint_appTop_projection (X : Scheme.{u}) (e : ℕ) (a : Γ(X, ⊤)) :
    (endpoint X e).appTop ((lineProjection X).appTop a) = a := by
  rw [← appTop_comp_apply, endpoint_projection, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem contract_endpoint (X : Scheme.{u}) (reverse side : Bool) :
    endpoint (AffineLine X) (if side then 1 else 0) ≫ contract X reverse =
      if reverse = side then 𝟙 (AffineLine X) else lineProjection X ≫ endpoint X 0 := by
  cases reverse <;> cases side <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, eq_self]
  all_goals
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, contract, AffineSpace.homOfVector_over,
        endpoint_projection, Category.comp_id, Category.id_comp]
      rw [← Category.assoc, endpoint_projection, Category.id_comp]
    · intro i
      simp only [appTop_comp_apply, contract, AffineSpace.homOfVector_appTop_coord,
        Bool.false_eq_true, if_false, if_true, map_mul, map_sub, map_one, endpoint_coord,
        Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, map_zero, zero_mul, one_mul,
        endpoint_appTop_projection, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private noncomputable def pullbackAlongComp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (M : Z.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback h).obj M :=
  (pullbackComp f g).app M ≪≫ (pullbackCongr e).app M

theorem OMA.solution : type_of% @OMA.S_mo_357196.main := by
  intro k _ _ X f _ _ _ V₁ V₂ hV₁ hV₂ h₀ _
  obtain ⟨e⟩ := h₀
  let p := lineProjection X
  -- Stabilize by the common zero fiber, pulled back to the first affine line.
  let K := (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback (endpoint X 0)).obj V₁)
  let E₁ := (Scheme.Modules.pullback (contract X false)).obj V₁
  let E₂ := (Scheme.Modules.pullback (contract X true)).obj V₂
  refine ⟨K, E₁ ⊞ E₂,
    vectorBundle_pullback p (vectorBundle_pullback (endpoint X 0) hV₁),
    vectorBundle_biprod (vectorBundle_pullback _ hV₁) (vectorBundle_pullback _ hV₂),
    ⟨?_⟩, ⟨?_⟩⟩
  · exact pullbackBiprod (endpoint (AffineLine X) 0) E₁ E₂ ≪≫
      biprod.mapIso
        (pullbackAlongComp (contract_endpoint X false false) V₁ ≪≫
          (pullbackId (AffineLine X)).app V₁)
        (pullbackAlongComp (contract_endpoint X true false) V₂ ≪≫
          (pullbackComp p (endpoint X 0)).symm.app V₂ ≪≫
          (Scheme.Modules.pullback p).mapIso e.symm)
  · exact pullbackBiprod (endpoint (AffineLine X) 1) E₁ E₂ ≪≫
      biprod.mapIso
        (pullbackAlongComp (contract_endpoint X false true) V₁ ≪≫
          (pullbackComp p (endpoint X 0)).symm.app V₁)
        (pullbackAlongComp (contract_endpoint X true true) V₂ ≪≫
          (pullbackId (AffineLine X)).app V₂) ≪≫
      biprod.braiding _ _
