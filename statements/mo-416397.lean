import Mathlib

/-!
# MathOverflow 416397: Does Grothendieck duality hold without taking RHom?

We formalize both interpretations of the question (including the author's clarification):
1. `ReadingUnderivedHom`: replacing `RHom` by the underived internal Hom cochain complex
   `internalHomComplex` for finite morphisms of affine Noetherian schemes `Spec S -> Spec R`
   and finitely generated (coherent) modules.
2. `ReadingH0RHom`: replacing `RHom` by its degree-0 sheaf cohomology `H^0(RHom)` (placed in
   degree 0) for the smooth projective morphism `P^1_Q -> Spec Q` with the structure sheaves
   `O_{P^1}[0]` and `Q[0]`.
-/

namespace OMA.S_mo_416397

open CategoryTheory Category Limits Opposite

/-- The underived internal Hom cochain complex of `R`-modules between two cochain complexes
`F` and `G` of `R`-modules, using Mathlib's `CochainComplex.HomComplex`. -/
noncomputable def internalHomComplex (R : Type) [CommRing R]
    (F G : CochainComplex (ModuleCat.{0} R) ℤ) : CochainComplex (ModuleCat.{0} R) ℤ where
  X i := ModuleCat.of R (CochainComplex.HomComplex.Cochain F G i)
  d i j := ModuleCat.ofHom (CochainComplex.HomComplex.δ_hom R F G i j)
  shape _ _ hij :=
    ModuleCat.hom_ext (LinearMap.ext fun z => CochainComplex.HomComplex.δ_shape _ _ hij z)
  d_comp_d' _ _ _ _ _ :=
    ModuleCat.hom_ext (LinearMap.ext fun z => CochainComplex.HomComplex.δ_δ _ _ _ z)

/-- Reading (A): Grothendieck duality with the underived internal Hom cochain complex
for finite morphisms of affine Noetherian schemes `Spec S -> Spec R` and finitely generated
modules `A` over `S` and `A'` over `R`. -/
def ReadingUnderivedHom : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (φ : R →+* S) [Algebra R S] (_ : algebraMap R S = φ) [Module.Finite R S]
    [HasDerivedCategory.{1} (ModuleCat.{0} S)] [HasDerivedCategory.{1} (ModuleCat.{0} R)]
    (Rf : DerivedCategory (ModuleCat.{0} S) ⥤ DerivedCategory (ModuleCat.{0} R))
    (_ : Nonempty (DerivedCategory.Q ⋙ Rf ≅
      (ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q))
    (fShriek : DerivedCategory (ModuleCat.{0} R) ⥤ DerivedCategory (ModuleCat.{0} S))
    (_ : Nonempty (Rf ⊣ fShriek))
    (A : ModuleCat.{0} S) [Module.Finite S A]
    (A' : ModuleCat.{0} R) [Module.Finite R A']
    (B : CochainComplex (ModuleCat.{0} S) ℤ)
    (_ : Nonempty (DerivedCategory.Q.obj B ≅
      fShriek.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj A')))),
    Nonempty (
      Rf.obj (DerivedCategory.Q.obj
        (internalHomComplex S ((CochainComplex.singleFunctor _ 0).obj A) B)) ≅
      DerivedCategory.Q.obj
        (internalHomComplex R
          ((CochainComplex.singleFunctor _ 0).obj ((ModuleCat.restrictScalars φ).obj A))
          ((CochainComplex.singleFunctor _ 0).obj A')))

/-- The standard three-object affine open cover poset `{U_0, U_1, U_01}` of `P^1_Q`. -/
inductive Cover3 : Type
  | u0
  | u1
  | u01

/-- Inclusion order on `Cover3`: `u01 <= u0` and `u01 <= u1`. -/
def Cover3.le : Cover3 → Cover3 → Prop
  | .u0, .u0 => True
  | .u1, .u1 => True
  | .u01, _ => True
  | _, _ => False

instance : Preorder Cover3 where
  le := Cover3.le
  le_refl a := match a with | .u0 => trivial | .u1 => trivial | .u01 => trivial
  le_trans a b c hab hbc := match a, b, c with
    | .u01, _, _ => trivial
    | .u0, .u0, .u0 => trivial
    | .u1, .u1, .u1 => trivial
    | .u0, .u0, .u1 => hbc
    | .u0, .u0, .u01 => hbc
    | .u0, .u1, _ => False.elim hab
    | .u0, .u01, _ => False.elim hab
    | .u1, .u0, _ => False.elim hab
    | .u1, .u01, _ => False.elim hab
    | .u1, .u1, .u0 => hbc
    | .u1, .u1, .u01 => hbc

/-- Chart inclusion `Q[t] -> Q[T, T^{-1}]` sending `t |-> T`. -/
noncomputable def p1Chart0Hom : Polynomial ℚ →+* LaurentPolynomial ℚ :=
  Polynomial.toLaurent

/-- Chart inclusion `Q[u] -> Q[T, T^{-1}]` sending `u |-> T^{-1}`. -/
noncomputable def p1Chart1Hom : Polynomial ℚ →+* LaurentPolynomial ℚ :=
  (Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℚ)).toRingHom

/-- Structure ring on each affine chart of `Cover3`. -/
noncomputable def p1RingObj : Cover3 → RingCat.{0}
  | .u0 => RingCat.of (Polynomial ℚ)
  | .u1 => RingCat.of (Polynomial ℚ)
  | .u01 => RingCat.of (LaurentPolynomial ℚ)

/-- Restriction morphism of rings on `Cover3^op`. -/
noncomputable def p1RingMap :
    ∀ {X Y : Cover3ᵒᵖ}, (X ⟶ Y) → (p1RingObj X.unop ⟶ p1RingObj Y.unop)
  | ⟨.u0⟩, ⟨.u0⟩, _ => 𝟙 _
  | ⟨.u1⟩, ⟨.u1⟩, _ => 𝟙 _
  | ⟨.u01⟩, ⟨.u01⟩, _ => 𝟙 _
  | ⟨.u0⟩, ⟨.u01⟩, _ => RingCat.ofHom p1Chart0Hom
  | ⟨.u1⟩, ⟨.u01⟩, _ => RingCat.ofHom p1Chart1Hom
  | ⟨.u0⟩, ⟨.u1⟩, f => False.elim (leOfHom f.unop)
  | ⟨.u1⟩, ⟨.u0⟩, f => False.elim (leOfHom f.unop)
  | ⟨.u01⟩, ⟨.u0⟩, f => False.elim (leOfHom f.unop)
  | ⟨.u01⟩, ⟨.u1⟩, f => False.elim (leOfHom f.unop)

/-- The structure presheaf of rings on the standard affine open cover of `P^1_Q`. -/
noncomputable def p1RingPresheaf : Cover3ᵒᵖ ⥤ RingCat.{0} where
  obj X := p1RingObj X.unop
  map f := p1RingMap f
  map_id X := match X with | ⟨.u0⟩ => rfl | ⟨.u1⟩ => rfl | ⟨.u01⟩ => rfl
  map_comp {X Y Z} f g := match X, Y, Z with
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u0⟩ => (Category.id_comp _).symm
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u01⟩ => (Category.id_comp _).symm
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u01⟩ => (Category.comp_id _).symm
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u1⟩ => (Category.id_comp _).symm
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u01⟩ => (Category.id_comp _).symm
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u01⟩ => (Category.comp_id _).symm
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u01⟩ => (Category.id_comp _).symm
    | ⟨.u0⟩, ⟨.u1⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u1⟩, ⟨.u0⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u0⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u01⟩, ⟨.u1⟩, _ => False.elim (leOfHom f.unop)
    | ⟨.u0⟩, ⟨.u0⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u0⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u1⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u1⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u0⟩ => False.elim (leOfHom g.unop)
    | ⟨.u01⟩, ⟨.u01⟩, ⟨.u1⟩ => False.elim (leOfHom g.unop)

/-- Morphism `u0 -> u01` in `Cover3^op`. -/
def p1Hom0 : op Cover3.u0 ⟶ op Cover3.u01 := (homOfLE (trivial : Cover3.u01 ≤ Cover3.u0)).op

/-- Morphism `u1 -> u01` in `Cover3^op`. -/
def p1Hom1 : op Cover3.u1 ⟶ op Cover3.u01 := (homOfLE (trivial : Cover3.u01 ≤ Cover3.u1)).op

/-- Quasi-coherence condition on `PresheafOfModules p1RingPresheaf`: both restriction maps
`M(U_0) -> M(U_01)` and `M(U_1) -> M(U_01)` are localizations at `X` (i.e. `t` and `u`). -/
def isQCohP1 : ObjectProperty (PresheafOfModules.{0} p1RingPresheaf) := fun M =>
  let _ : Module (Polynomial ℚ) (M.obj (op Cover3.u0)) := (M.obj (op Cover3.u0)).isModule
  let _ : Module (Polynomial ℚ) (M.obj (op Cover3.u1)) := (M.obj (op Cover3.u1)).isModule
  let _ : Module (Polynomial ℚ)
      ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom0).hom).obj (M.obj (op Cover3.u01))) :=
    ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom0).hom).obj
      (M.obj (op Cover3.u01))).isModule
  let _ : Module (Polynomial ℚ)
      ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom1).hom).obj (M.obj (op Cover3.u01))) :=
    ((ModuleCat.restrictScalars (p1RingPresheaf.map p1Hom1).hom).obj
      (M.obj (op Cover3.u01))).isModule
  IsLocalizedModule (Submonoid.powers (Polynomial.X : Polynomial ℚ)) (M.map p1Hom0).hom ∧
  IsLocalizedModule (Submonoid.powers (Polynomial.X : Polynomial ℚ)) (M.map p1Hom1).hom

/-- The category of quasi-coherent sheaves on `P^1_Q`, modeled via the standard affine cover. -/
abbrev QCohP1 : Type 1 := isQCohP1.FullSubcategory

/-- Evaluation of a quasi-coherent sheaf on `U_0` as a `Q`-vector space. -/
noncomputable def ev0 : QCohP1 ⥤ ModuleCat.{0} ℚ :=
  isQCohP1.ι ⋙ PresheafOfModules.evaluation p1RingPresheaf (op .u0) ⋙
    ModuleCat.restrictScalars (Polynomial.C : ℚ →+* Polynomial ℚ)

/-- Evaluation of a quasi-coherent sheaf on `U_1` as a `Q`-vector space. -/
noncomputable def ev1 : QCohP1 ⥤ ModuleCat.{0} ℚ :=
  isQCohP1.ι ⋙ PresheafOfModules.evaluation p1RingPresheaf (op .u1) ⋙
    ModuleCat.restrictScalars (Polynomial.C : ℚ →+* Polynomial ℚ)

/-- Evaluation of a quasi-coherent sheaf on `U_01` as a `Q`-vector space. -/
noncomputable def ev01 : QCohP1 ⥤ ModuleCat.{0} ℚ :=
  isQCohP1.ι ⋙ PresheafOfModules.evaluation p1RingPresheaf (op .u01) ⋙
    ModuleCat.restrictScalars (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)

instance : ev01.Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Pair evaluation `M |-> M(U_0) × M(U_1)` as a `Q`-vector space. -/
noncomputable def ev01Pair : QCohP1 ⥤ ModuleCat.{0} ℚ where
  obj M := ModuleCat.of ℚ (ev0.obj M × ev1.obj M)
  map f := ModuleCat.ofHom (LinearMap.prodMap (ev0.map f).hom (ev1.map f).hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance : ev01Pair.Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Restriction map `M(U_0) -> M(U_01)` over `Q`. -/
noncomputable def cechRes0 : ev0 ⟶ ev01 where
  app M :=
    (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* Polynomial ℚ)).map (M.obj.map p1Hom0) ≫
      (ModuleCat.restrictScalarsComp' (Polynomial.C : ℚ →+* Polynomial ℚ) p1Chart0Hom
        (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)
        (RingHom.ext Polynomial.toLaurent_C).symm).inv.app (M.obj.obj (op .u01))
  naturality _ _ f :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (PresheafOfModules.naturality_apply f.hom p1Hom0 x).symm)

/-- Restriction map `M(U_1) -> M(U_01)` over `Q`. -/
noncomputable def cechRes1 : ev1 ⟶ ev01 where
  app M :=
    (ModuleCat.restrictScalars (Polynomial.C : ℚ →+* Polynomial ℚ)).map (M.obj.map p1Hom1) ≫
      (ModuleCat.restrictScalarsComp' (Polynomial.C : ℚ →+* Polynomial ℚ) p1Chart1Hom
        (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)
        (RingHom.ext fun r => (Polynomial.aeval_C _ r).symm)).inv.app (M.obj.obj (op .u01))
  naturality _ _ f :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (PresheafOfModules.naturality_apply f.hom p1Hom1 x).symm)

/-- Cech differential `M(U_0) × M(U_1) -> M(U_01)` sending `(x_0, x_1) |-> r_0(x_0) - r_1(x_1)`. -/
noncomputable def cechNatTrans : ev01Pair ⟶ ev01 where
  app M :=
    let _ : Module ℚ (ev0.obj M) := (ev0.obj M).isModule
    let _ : Module ℚ (ev1.obj M) := (ev1.obj M).isModule
    let _ : Module ℚ (ev01.obj M) := (ev01.obj M).isModule
    ModuleCat.ofHom (Y := ev01.obj M)
      ((cechRes0.app M).hom.comp (LinearMap.fst ℚ (ev0.obj M) (ev1.obj M)) -
        (cechRes1.app M).hom.comp (LinearMap.snd ℚ (ev0.obj M) (ev1.obj M)))
  naturality _ _ f :=
    ModuleCat.hom_ext (LinearMap.ext fun p =>
      (congrArg₂ Sub.sub
        (PresheafOfModules.naturality_apply f.hom p1Hom0 p.1).symm
        (PresheafOfModules.naturality_apply f.hom p1Hom1 p.2).symm).trans
      (map_sub (ev01.map f).hom _ _).symm)

/-- The Cech differential lifted to cochain complexes of quasi-coherent sheaves on `P^1_Q`. -/
noncomputable def cechComplexDiff (F : CochainComplex QCohP1 ℤ) :
    (ev01Pair.mapHomologicalComplex (ComplexShape.up ℤ)).obj F ⟶
      (ev01.mapHomologicalComplex (ComplexShape.up ℤ)).obj F where
  f n := cechNatTrans.app (F.X n)
  comm' i j _ := (cechNatTrans.naturality (F.d i j)).symm

/-- Naturality of `cechComplexDiff` on morphisms of cochain complexes. -/
noncomputable def cechComplexDiffNat :
    ev01Pair.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      ev01.mapHomologicalComplex (ComplexShape.up ℤ) where
  app := cechComplexDiff
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n => cechNatTrans.naturality (φ.f n)

/-- The Cech complex functor `CochainComplex QCohP1 Z -> CochainComplex (ModuleCat Q) Z`
computing `Rf_*` for `f : P^1_Q -> Spec Q` via the mapping cocone of `r_0 - r_1`. -/
noncomputable def cechFunctor :
    CochainComplex QCohP1 ℤ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ where
  obj F := CochainComplex.mappingCocone (cechComplexDiff F)
  map φ := (shiftFunctor (CochainComplex (ModuleCat.{0} ℚ) ℤ) (-1 : ℤ)).map
    (CochainComplex.mappingCone.map (cechComplexDiff _) (cechComplexDiff _)
      ((ev01Pair.mapHomologicalComplex _).map φ)
      ((ev01.mapHomologicalComplex _).map φ)
      (cechComplexDiffNat.naturality φ).symm)
  map_id F :=
    (congrArg (shiftFunctor _ (-1 : ℤ)).map (
      (fun a b ha hb _ => match a, b, ha, hb with
        | _, _, rfl, rfl => CochainComplex.mappingCone.map_id (cechComplexDiff F))
        ((ev01Pair.mapHomologicalComplex _).map (𝟙 F))
        ((ev01.mapHomologicalComplex _).map (𝟙 F))
        ((ev01Pair.mapHomologicalComplex _).map_id F)
        ((ev01.mapHomologicalComplex _).map_id F)
        (cechComplexDiffNat.naturality (𝟙 F)).symm)).trans
      ((shiftFunctor _ (-1 : ℤ)).map_id _)
  map_comp φ ψ :=
    (congrArg (shiftFunctor _ (-1 : ℤ)).map (
      (fun a b ha hb _ => match a, b, ha, hb with
        | _, _, rfl, rfl =>
          CochainComplex.mappingCone.map_comp (cechComplexDiff _) (cechComplexDiff _)
            (cechComplexDiff _)
            ((ev01Pair.mapHomologicalComplex _).map φ)
            ((ev01.mapHomologicalComplex _).map φ)
            (cechComplexDiffNat.naturality φ).symm
            ((ev01Pair.mapHomologicalComplex _).map ψ)
            ((ev01.mapHomologicalComplex _).map ψ)
            (cechComplexDiffNat.naturality ψ).symm)
        ((ev01Pair.mapHomologicalComplex _).map (φ ≫ ψ))
        ((ev01.mapHomologicalComplex _).map (φ ≫ ψ))
        ((ev01Pair.mapHomologicalComplex _).map_comp φ ψ)
        ((ev01.mapHomologicalComplex _).map_comp φ ψ)
        (cechComplexDiffNat.naturality (φ ≫ ψ)).symm)).trans
      ((shiftFunctor _ (-1 : ℤ)).map_comp _ _)

/-- Reading (B) (author's clarification): Grothendieck duality with `H^0(RHom)` (placed in
degree 0) instead of the full `RHom` complex, tested on the smooth projective morphism
`f : P^1_Q -> Spec Q` for the structure sheaves `A = O_{P^1}[0]` and `A' = Q[0]`.
Since `RHom_{P^1}(O_{P^1}[0], f^!(Q[0])) = f^!(Q[0])`, the left-hand side is
`Rf_*(H^0(f^!(Q[0]))[0])`; over the field `Q`, `internalHomComplex Q` computes `RHom_Q`, so
the right-hand side is `H^0(RHom_Q(Rf_*(O_{P^1}[0]), Q[0]))[0]`. -/
def ReadingH0RHom : Prop :=
  ∀ [isQCohP1.ContainsZero] [isQCohP1.IsClosedUnderKernels]
    [isQCohP1.IsClosedUnderCokernels] [isQCohP1.IsClosedUnderFiniteProducts]
    [HasDerivedCategory.{1} QCohP1] [HasDerivedCategory.{1} (ModuleCat.{0} ℚ)]
    (hO : isQCohP1 (PresheafOfModules.unit p1RingPresheaf))
    (Rf : DerivedCategory QCohP1 ⥤ DerivedCategory (ModuleCat.{0} ℚ))
    (_ : Nonempty (DerivedCategory.Q ⋙ Rf ≅ cechFunctor ⋙ DerivedCategory.Q))
    (fShriek : DerivedCategory (ModuleCat.{0} ℚ) ⥤ DerivedCategory QCohP1)
    (_ : Nonempty (Rf ⊣ fShriek)),
    Nonempty (
      Rf.obj ((DerivedCategory.singleFunctor QCohP1 0).obj
        ((DerivedCategory.homologyFunctor QCohP1 0).obj
          (fShriek.obj ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
            (ModuleCat.of ℚ ℚ))))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (DerivedCategory.Q.obj
            (internalHomComplex ℚ
              (cechFunctor.obj ((CochainComplex.singleFunctor QCohP1 0).obj
                ⟨PresheafOfModules.unit p1RingPresheaf, hO⟩))
              ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ))))))

theorem main : ReadingUnderivedHom ∨ ReadingH0RHom := by sorry

end OMA.S_mo_416397
