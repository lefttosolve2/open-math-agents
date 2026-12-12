import OMAStatements.S_mo_84468
import Mathlib

-- Problem: mo-84468
-- Upstream: https://mathoverflow.net/questions/84468
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_84468

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct Pointwise

universe u

noncomputable section

theorem ideal_projective {L : Type u} [Field L] [NumberField L]
    (P : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers L)) L) :
    Module.Projective (NumberField.RingOfIntegers L) ↥(P : Submodule (NumberField.RingOfIntegers L) L) := by
  by_cases h : P = 0
  · subst P
    apply Module.Projective.of_lifting_property''
    intro f hf
    refine ⟨0, ?_⟩
    ext x
    have hx : x = 0 := by
      apply Subtype.ext
      change (x : L) = 0
      exact (FractionalIdeal.mem_zero_iff _).mp x.property
    subst x
    simp
  · apply Submodule.projective_of_isUnit
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(↑(P⁻¹) : Submodule (NumberField.RingOfIntegers L) L), ?_⟩
    rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ h, FractionalIdeal.coe_one]

theorem integral_retract {X Y : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ X)
    (h : i ≫ p = 𝟙 X) [IsIntegral Y] : IsIntegral X := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hs : ∀ x : X, p (i x) = x := by
    intro x
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hirr : IrreducibleSpace X :=
    Function.Surjective.irreducibleSpace p.continuous (fun x => ⟨i x, hs x⟩)
  refine ⟨hirr, ⟨fun U => ?_⟩⟩
  have hle : U ≤ i ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    intro x hx
    change p (i x) ∈ U
    rwa [hs]
  have hh : p.app U ≫ i.appLE (p ⁻¹ᵁ U) U hle = 𝟙 Γ(X, U) := by
    have hid (f : X ⟶ X) (hf : f = 𝟙 X) (hle' : U ≤ f ⁻¹ᵁ U) :
        f.appLE U U hle' = 𝟙 Γ(X, U) := by
      subst f
      have he : (homOfLE hle').op = 𝟙 (op U) := Subsingleton.elim _ _
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (congrArg (fun q : op U ⟶ op U => X.presheaf.map q) he).trans (X.presheaf.map_id _)
    exact (Scheme.Hom.comp_appLE i p U U hle).symm.trans (hid _ h hle)
  apply isReduced_of_injective (p.app U).hom
  intro a b hab
  have eq := congrArg (fun f : Γ(X,U) ⟶ Γ(X,U) => f a) hh
  have eq' := congrArg (fun f : Γ(X,U) ⟶ Γ(X,U) => f b) hh
  change i.appLE (p ⁻¹ᵁ U) U hle (p.app U a) = a at eq
  change i.appLE (p ⁻¹ᵁ U) U hle (p.app U b) = b at eq'
  change p.app U a = p.app U b at hab
  rw [hab] at eq
  exact eq.symm.trans eq' 

theorem proper_retract {S : Scheme.{u}} {X Y : Over S}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) [IsProper Y.hom] :
    IsProper X.hom := by
  have hp : IsSeparated (p.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left X.hom
  have hi : i.left ≫ p.left = 𝟙 X.left := congrArg (fun f : X ⟶ X => f.left) h
  have : IsClosedImmersion (i.left ≫ p.left) := by rw [hi]; infer_instance
  have : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left p.left
  rw [← Over.w i]
  infer_instance

theorem geo_retract {S : Scheme.{u}} {X Y : Over S}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral X.hom := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun e h => IsIntegral.of_isIso e.hom⟩
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  let G := Over.pullback y
  have hh : G.map i ≫ G.map p = 𝟙 (G.obj X) := by rw [← G.map_comp, h, G.map_id]
  have hi : (G.map i).left ≫ (G.map p).left = 𝟙 (G.obj X).left :=
    congrArg (fun f : G.obj X ⟶ G.obj X => f.left) hh
  have : IsIntegral (G.obj Y).left :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := Y.hom)) K y
  exact integral_retract (G.map i).left (G.map p).left hi

theorem geo_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [GeometricallyIntegral f] [GeometricallyIntegral g] [Flat f] [UniversallyOpen f]
    [IsProper g] : GeometricallyIntegral (f ≫ g) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun e h => IsIntegral.of_isIso e.hom⟩
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  have : IsIntegral (pullback g y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := g)) K y
  have : IsLocallyNoetherian (pullback g y) := by
    have : IsProper (pullback.snd g y) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g y)
  have : IsIntegral (pullback f (pullback.fst g y)) := inferInstance
  exact IsIntegral.of_isIso (pullbackRightPullbackFstIso g y f).hom

theorem prod_good {k : Type u} [Field k] (X Y : Over (Spec (.of k)))
    [IsProper X.hom] [IsProper Y.hom] [GeometricallyIntegral X.hom] [GeometricallyIntegral Y.hom] :
    IsProper (X ⨯ Y).hom ∧ GeometricallyIntegral (X ⨯ Y).hom := by
  let p : (X ⨯ Y) ⟶ X := prod.fst
  have hs : IsPullback p.left (prod.snd (X := X) (Y := Y)).left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd X Y)
  have : Flat Y.hom := inferInstance
  have : UniversallyOpen Y.hom := inferInstance
  have : IsProper p.left := MorphismProperty.of_isPullback hs.flip inferInstance
  have : GeometricallyIntegral p.left := MorphismProperty.of_isPullback hs.flip inferInstance
  have : Flat p.left := MorphismProperty.of_isPullback hs.flip inferInstance
  have : UniversallyOpen p.left := MorphismProperty.of_isPullback hs.flip inferInstance
  rw [← Over.w p]
  exact ⟨inferInstance, geo_comp _ _⟩


theorem geo_id (S : Scheme.{u}) : GeometricallyIntegral (𝟙 S) := by
  constructor
  intro K _ y Z f g h
  have : IsIso g := h.isIso_snd_of_isIso
  exact IsIntegral.of_isIso (inv g)

def power {S : Scheme.{u}} (A : Over S) : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | n + 1 => A ⨯ power A n

theorem power_good {k : Type u} [Field k] (A : Over (Spec (.of k)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] (n : ℕ) :
    IsProper (power A n).hom ∧ GeometricallyIntegral (power A n).hom := by
  induction n with
  | zero =>
    change IsProper (𝟙 _) ∧ GeometricallyIntegral (𝟙 _)
    exact ⟨inferInstance, geo_id _⟩
  | succ n ih =>
    have hp := ih.1
    have hg := ih.2
    exact prod_good A (power A n)

def powerEquiv {S : Scheme.{u}} (A T : Over S) (n : ℕ) :
    (T ⟶ power A n) ≃ (Fin n → (T ⟶ A)) := by
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, fun _ => Over.homMk T.hom, ?_, ?_⟩
    · intro f
      ext
      exact (Over.w f).symm.trans (Category.comp_id _)
    · intro x
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    change (T ⟶ A ⨯ power A n) ≃ _
    exact
      { toFun := fun f => Fin.cons (f ≫ prod.fst) (ih (f ≫ prod.snd))
        invFun := fun f => prod.lift (f 0) (ih.symm (Fin.tail f))
        left_inv := fun f => by
          apply prod.hom_ext
          · simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
            exact prod.lift_fst _ _
          · simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
            exact prod.lift_snd _ _
        right_inv := fun f => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            exact prod.lift_fst _ _
          · simp only [Fin.cons_succ]
            rw [prod.lift_snd, Equiv.apply_symm_apply]
            rfl }

theorem powerEquiv_natural {S : Scheme.{u}} (A : Over S) (n : ℕ)
    {T T' : Over S} (f : T ⟶ T') (g : T' ⟶ power A n) (j : Fin n) :
    powerEquiv A T n (f ≫ g) j = f ≫ powerEquiv A T' n g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change Fin.cons (α := fun _ : Fin (n+1) => T ⟶ A) ((f ≫ g) ≫ prod.fst) (powerEquiv A T n ((f ≫ g) ≫ prod.snd)) 0 =
        f ≫ Fin.cons (α := fun _ : Fin (n+1) => T' ⟶ A) (g ≫ prod.fst) (powerEquiv A T' n (g ≫ prod.snd)) 0
      simp only [Fin.cons_zero]
      exact Category.assoc f g prod.fst
    · change Fin.cons (α := fun _ : Fin (n+1) => T ⟶ A) ((f ≫ g) ≫ prod.fst) (powerEquiv A T n ((f ≫ g) ≫ prod.snd)) i.succ =
        f ≫ Fin.cons (α := fun _ : Fin (n+1) => T' ⟶ A) (g ≫ prod.fst) (powerEquiv A T' n (g ≫ prod.snd)) i.succ
      simp only [Fin.cons_succ]
      exact ih (g ≫ prod.snd) i

theorem repr_retract {C : Type*} [Category.{u} C] [HasEqualizers C]
    {H G : Cᵒᵖ ⥤ Type u} {A : C} (rep : G.RepresentableBy A)
    (i : H ⟶ G) (p : G ⟶ H) (h : i ≫ p = 𝟙 H) :
    ∃ B : C, Nonempty (H.RepresentableBy B) ∧ Nonempty (Retract B A) := by
  let a : H ⟶ yoneda.obj A := i ≫ rep.toIso.inv
  let b : yoneda.obj A ⟶ H := rep.toIso.hom ≫ p
  have hab : a ≫ b = 𝟙 H := by simp [a, b, h]
  let d : A ⟶ A := yoneda.preimage (b ≫ a)
  have hd : yoneda.map d = b ≫ a := yoneda.map_preimage _
  have hdd : d ≫ d = d := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hd]
    simp [Category.assoc, ← Category.assoc a b, hab]
  have : IsIdempotentComplete C :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).mpr
      (fun _ _ _ => inferInstance)
  obtain ⟨B, j, r, hjr, hrj⟩ := IsIdempotentComplete.idempotents_split A d hdd
  refine ⟨B, ⟨Functor.representableByEquiv.symm ?_⟩, ⟨⟨j, r, hjr⟩⟩⟩
  refine { hom := yoneda.map j ≫ b, inv := a ≫ yoneda.map r
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [Category.assoc, ← Category.assoc b a, ← hd, ← Functor.map_comp, ← Functor.map_comp]
    simp [← hrj, hjr]
  · rw [Category.assoc, ← Functor.map_comp_assoc, hrj, hd]
    simp [← Category.assoc, hab]


def forgetUG (R : Type u) [CommRing R] : ModuleCat.{u} R ⥤ AddGrpCat.{u} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat ⋙ forget₂ AddCommGrpCat AddGrpCat

def tensorPresheaf {C : Type*} [Category.{u} C] {R : Type u} [CommRing R]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R) : ModuleCat.{u} R ⥤ (Cᵒᵖ ⥤ Type u) :=
  (curriedTensor (ModuleCat.{u} R)).flip ⋙
    (Functor.whiskeringLeft Cᵒᵖ (ModuleCat.{u} R) (ModuleCat.{u} R)).obj F ⋙
    (Functor.whiskeringRight Cᵒᵖ (ModuleCat.{u} R) (Type u)).obj
      (forgetUG R ⋙ forget AddGrpCat)

theorem coord_natural {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (n : ℕ) (f : M →ₗ[R] N) (x : M ⊗[R] (Fin n → R)) (j : Fin n) :
    TensorProduct.piScalarRight R R N (Fin n) (f.rTensor (Fin n → R) x) j =
      f (TensorProduct.piScalarRight R R M (Fin n) x j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m r =>
    rw [LinearMap.rTensor_tmul]
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

def pointEquiv {S : Scheme.{u}} {R : Type u} [CommRing R] (A : AddGrp (Over S))
    (F : (Over S)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : F ⋙ forgetUG R ≅ yonedaAddGrpObj A.X) (X : Over S) :
    F.obj (op X) ≃ (X ⟶ A.X) :=
  ((Functor.isoWhiskerRight e (forget AddGrpCat)).app (op X)).toEquiv

theorem point_natural {S : Scheme.{u}} {R : Type u} [CommRing R] (A : AddGrp (Over S))
    (F : (Over S)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : F ⋙ forgetUG R ≅ yonedaAddGrpObj A.X) {X X' : Over S}
    (f : X ⟶ X') (g : X' ⟶ A.X) :
    (pointEquiv A F e X).symm (f ≫ g) =
      (F.map f.op).hom ((pointEquiv A F e X').symm g) := by
  exact (Functor.isoWhiskerRight e (forget AddGrpCat)).inv.naturality_apply f.op g

def free_rep {S : Scheme.{u}} {R : Type u} [CommRing R] (A : AddGrp (Over S))
    (F : (Over S)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : F ⋙ forgetUG R ≅ yonedaAddGrpObj A.X) (n : ℕ) :
    ((tensorPresheaf F).obj (ModuleCat.of R (Fin n → R))).RepresentableBy (power A.X n) := by
  refine
    { homEquiv := fun {X} =>
        (powerEquiv A.X X n).trans <|
          (Equiv.piCongrRight (fun _ : Fin n => (pointEquiv A F e X).symm)).trans
            (TensorProduct.piScalarRight R R (F.obj (op X)) (Fin n)).symm.toEquiv
      homEquiv_comp := ?_ }
  intro X X' f g
  let h := TensorProduct.piScalarRight R R (F.obj (op X)) (Fin n)
  let h' := TensorProduct.piScalarRight R R (F.obj (op X')) (Fin n)
  apply h.injective
  change h (h.symm (fun j => (pointEquiv A F e X).symm (powerEquiv A.X X n (f ≫ g) j))) =
    h ((F.map f.op).hom.rTensor (Fin n → R)
      (h'.symm (fun j => (pointEquiv A F e X').symm (powerEquiv A.X X' n g j))))
  funext j
  rw [h.apply_symm_apply, coord_natural, h'.apply_symm_apply, powerEquiv_natural]
  exact point_natural A F e f (powerEquiv A.X X' n g j)

end
end OMA.Aux_mo_84468

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory OMA.Aux_mo_84468
open scoped TensorProduct CategoryTheory.AddMonObj

theorem OMA.solution : type_of% @OMA.S_mo_84468.main := by
  intro k L hk hL hNF
  dsimp only
  intro A hp hg hc F e hinj P
  classical
  let R := NumberField.RingOfIntegers L
  let S := Spec (CommRingCat.of k)
  have : _root_.IsNoetherian R ↥(P : Submodule R L) :=
    FractionalIdeal.isNoetherian P
  have : Module.Projective R ↥(P : Submodule R L) := ideal_projective P
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R ↥(P : Submodule R L)
  obtain ⟨g, hfg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let M := ModuleCat.of R ↥(P : Submodule R L)
  let Q := ModuleCat.of R (Fin n → R)
  let i : M ⟶ Q := ModuleCat.ofHom g
  let p : Q ⟶ M := ModuleCat.ofHom f
  have hip : i ≫ p = 𝟙 M := ModuleCat.hom_ext hfg
  let T := tensorPresheaf F
  have ht : T.map i ≫ T.map p = 𝟙 (T.obj M) := by rw [← T.map_comp, hip, T.map_id]
  obtain ⟨B, ⟨rep⟩, ⟨z⟩⟩ := repr_retract (free_rep A F e n) (T.map i) (T.map p) ht
  have hpow := power_good A.X n
  have hp' := hpow.1
  have hg' := hpow.2
  have hbP : IsProper B.hom := proper_retract z.i z.r z.retract
  have hbG : GeometricallyIntegral B.hom := geo_retract z.i z.r z.retract
  let H : (Over S)ᵒᵖ ⥤ AddGrpCat.{_} := F ⋙ tensorRight M ⋙ forgetUG R
  have repH : (H ⋙ forget AddGrpCat).RepresentableBy B := rep
  let : AddGrpObj B := AddGrpObj.ofRepresentableBy B H repH
  let iso : yonedaAddGrpObj B ≅ H := yonedaAddGrpObjIsoOfRepresentableBy B H repH
  refine ⟨AddGrp.mk B, hbP, hbG, ?_, ⟨iso.symm⟩⟩
  change IsCommAddMonObj B
  rw [isCommAddMonObj_iff_isAddCommutative]
  intro X
  rw [isAddCommutative_iff]
  intro a b
  let ee : (X ⟶ B) ≃+ ((F.obj (op X)) ⊗[R] ↥(P : Submodule R L)) :=
    (iso.app (op X)).addGroupIsoToAddEquiv
  apply ee.injective
  simp only [map_add]
  exact add_comm _ _
