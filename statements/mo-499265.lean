import Mathlib

/-!
# Solidification and completion

Source: https://mathoverflow.net/questions/499265

Let `R` be an `I`-adically complete commutative ring for a finitely generated ideal `I`,
endowed with its `I`-adic topology, and let `A` be a (solid) analytic ring whose underlying
condensed ring is the condensification `R_cond` of `R`. Let `M` be an `I`-adically separated
condensed `R_cond`-module, with `I`-adic completion `Mhat`.

MO 499265 asks whether the solidification of `M` equals the solidification of `Mhat`,
equivalently (by adjunction and the Yoneda lemma, as noted in the source) whether for every
solid `A`-module `X`, the natural restriction map `Hom(Mhat, X) → Hom(M, X)` is bijective.

Formalization notes:
* We work in light condensed mathematics (`LightProfinite.{0}` and `LightCondensed.{0}`),
  the standard Clausen–Scholze framework for analytic rings and solid modules in Mathlib.
* A light condensed ring is a sheaf of commutative rings on `LightProfinite.{0}`, and a
  condensed module over it is a sheaf of abelian groups equipped with a natural sectionwise
  ring action.
* `SolidAnalyticRing` encodes the Clausen–Scholze analytic ring axioms (functorial measure
  modules preserving finite coproducts, normalized at a point, natural Dirac map, completeness
  of every measure module, and solidity of every measure module over `ℤ_■` via bijectivity of
  `1 - shift*` on null-sequences).
* `IsAdicCompletion` characterizes `M / I^k M` and `Mhat = lim_k (M / I^k M)` by their exact
  categorical universal properties in condensed `R_cond`-modules.
-/

namespace OMA.S_mo_499265

open CategoryTheory Limits Opposite

/-- The category of light condensed commutative rings. -/
abbrev LightCondRing := LightCondensed.{0} CommRingCat.{0}

/-- The category of light condensed abelian groups (sheaves of `AddCommGrpCat`). -/
abbrev LightCondAdd := LightCondensed.{0} AddCommGrpCat.{0}

/-- The presheaf of continuous maps into a topological commutative ring `R`. -/
def condensifyRingPresheaf (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    LightProfinite.{0}ᵒᵖ ⥤ CommRingCat.{0} where
  obj S := CommRingCat.of C(S.unop, R)
  map f := CommRingCat.ofHom
    { toFun := fun g => g.comp f.unop.hom.hom
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The condensification of a topological commutative ring `R` as a light condensed ring. -/
noncomputable def condensifyRing (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : LightCondRing where
  obj := condensifyRingPresheaf R
  property :=
    Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (condensifyRingPresheaf R)
      (CategoryTheory.forget CommRingCat.{0})
      ((TopCat.toLightCondSet (TopCat.of R)).property)

/-- The constant continuous section associated to `r : R` on `S`. -/
def constSection (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (S : LightProfinite.{0}ᵒᵖ) (r : R) : (condensifyRing R).obj.obj S :=
  ContinuousMap.const S.unop r

/-- A light condensed module over a light condensed commutative ring `R_cond`. -/
structure CondMod (R_cond : LightCondRing) where
  ab : LightCondAdd
  act : ∀ (S : LightProfinite.{0}ᵒᵖ), R_cond.obj.obj S →+* AddMonoid.End (ab.obj.obj S)
  act_nat : ∀ {S T : LightProfinite.{0}ᵒᵖ} (f : S ⟶ T) (r : R_cond.obj.obj S)
    (x : ab.obj.obj S),
      ab.obj.map f (act S r x) = act T (R_cond.obj.map f r) (ab.obj.map f x)

/-- A morphism of light condensed `R_cond`-modules. -/
structure CondModHom {R_cond : LightCondRing} (M N : CondMod R_cond) where
  toHom : M.ab ⟶ N.ab
  map_act : ∀ (S : LightProfinite.{0}ᵒᵖ) (r : R_cond.obj.obj S) (x : M.ab.obj.obj S),
    toHom.hom.app S (M.act S r x) = N.act S r (toHom.hom.app S x)

/-- Identity morphism of condensed `R_cond`-modules. -/
def CondModHom.id {R_cond : LightCondRing} (M : CondMod R_cond) : CondModHom M M where
  toHom := 𝟙 M.ab
  map_act _ _ _ := rfl

/-- Composition of morphisms of condensed `R_cond`-modules. -/
def CondModHom.comp {R_cond : LightCondRing} {L M N : CondMod R_cond}
    (g : CondModHom M N) (f : CondModHom L M) : CondModHom L N where
  toHom := f.toHom ≫ g.toHom
  map_act S r x :=
    Eq.trans (congrArg (g.toHom.hom.app S) (f.map_act S r x)) (g.map_act S r _)

/-- An isomorphism of light condensed `R_cond`-modules. -/
structure CondModIso {R_cond : LightCondRing} (M N : CondMod R_cond) where
  hom : CondModHom M N
  inv : CondModHom N M
  hom_inv_id : inv.comp hom = CondModHom.id M
  inv_hom_id : hom.comp inv = CondModHom.id N

/-- Underlying abelian-group presheaf of a light condensed commutative ring. -/
def selfAbPresheaf (R_cond : LightCondRing) : LightProfinite.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj S := AddCommGrpCat.of (R_cond.obj.obj S)
  map f := AddCommGrpCat.ofHom (R_cond.obj.map f).hom.toAddMonoidHom
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    congrArg (fun g : R_cond.obj.obj S ⟶ R_cond.obj.obj S => g x) (R_cond.obj.map_id S))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    congrArg (fun h : R_cond.obj.obj _ ⟶ R_cond.obj.obj _ => h x) (R_cond.obj.map_comp f g))

/-- A light condensed commutative ring viewed as a module over itself. -/
noncomputable def selfCondMod (R_cond : LightCondRing) : CondMod R_cond where
  ab :=
    { obj := selfAbPresheaf R_cond
      property := Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (selfAbPresheaf R_cond)
        (CategoryTheory.forget AddCommGrpCat.{0})
        (Presheaf.isSheaf_comp_of_isSheaf (coherentTopology LightProfinite.{0}) R_cond.obj
          (CategoryTheory.forget CommRingCat.{0}) R_cond.property) }
  act S :=
    { toFun := fun r =>
        { toFun := fun (x : R_cond.obj.obj S) => (r * x : R_cond.obj.obj S)
          map_zero' := mul_zero r
          map_add' := mul_add r }
      map_one' := AddMonoidHom.ext (fun x : R_cond.obj.obj S => one_mul x)
      map_mul' := fun a b => AddMonoidHom.ext (fun x : R_cond.obj.obj S => mul_assoc a b x)
      map_zero' := AddMonoidHom.ext (fun x : R_cond.obj.obj S => zero_mul x)
      map_add' := fun a b => AddMonoidHom.ext (fun x : R_cond.obj.obj S => add_mul a b x) }
  act_nat f r x := map_mul (R_cond.obj.map f).hom r x

/-- The unit element `1` in `(selfCondMod R_cond)(*)`. -/
def selfCondModOne (R_cond : LightCondRing) :
    (selfCondMod R_cond).ab.obj.obj ⟨LightProfinite.of PUnit⟩ :=
  (1 : R_cond.obj.obj ⟨LightProfinite.of PUnit⟩)

/-- Continuous left inclusion into a disjoint union of light profinite spaces. -/
def sumInl (S₁ S₂ : LightProfinite.{0}) : S₁ ⟶ LightProfinite.of (S₁ ⊕ S₂) :=
  CompHausLike.ofHom _ ⟨Sum.inl, continuous_inl⟩

/-- Continuous right inclusion into a disjoint union of light profinite spaces. -/
def sumInr (S₁ S₂ : LightProfinite.{0}) : S₂ ⟶ LightProfinite.of (S₁ ⊕ S₂) :=
  CompHausLike.ofHom _ ⟨Sum.inr, continuous_inr⟩

/-- The shift endomorphism `n ↦ n + 1, ∞ ↦ ∞` of `ℕ ∪ {∞}`. -/
def shiftMap : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty :=
  CompHausLike.ofHom _
    { toFun := fun
        | OnePoint.infty => OnePoint.infty
        | OnePoint.some n => OnePoint.some (n + 1)
      continuous_toFun := (OnePoint.continuous_iff_from_nat _).mpr
        (((OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id).comp
          (Filter.tendsto_add_atTop_nat 1)) }

/-- Inclusion of `S` as `{∞} × S` inside `(ℕ ∪ {∞}) × S`. -/
def inftyIncl (S : LightProfinite.{0}) : S ⟶ LightProfinite.of (OnePoint ℕ × S) :=
  CompHausLike.ofHom _ ⟨fun s => (OnePoint.infty, s), continuous_const.prodMk continuous_id⟩

/-- Product of the shift map on `ℕ ∪ {∞}` with the identity on `S`. -/
def shiftProd (S : LightProfinite.{0}) :
    LightProfinite.of (OnePoint ℕ × S) ⟶ LightProfinite.of (OnePoint ℕ × S) :=
  CompHausLike.ofHom _
    ⟨fun p => (shiftMap.hom.hom p.1, p.2), shiftMap.hom.hom.continuous.prodMap continuous_id⟩

/-- Null-sequences in a light condensed abelian group `X` parameterized by `S`. -/
def NullSeq (X : LightCondAdd) (S : LightProfinite.{0}) : Type :=
  { x : X.obj.obj ⟨LightProfinite.of (OnePoint ℕ × S)⟩ //
    X.obj.map (inftyIncl S).op x = 0 }

/-- The operator `1 - shift*` on parameterized null-sequences of `X`. -/
def oneSubShift (X : LightCondAdd) (S : LightProfinite.{0}) (x : NullSeq X S) :
    NullSeq X S :=
  ⟨x.1 - X.obj.map (shiftProd S).op x.1,
    Eq.trans (map_sub (X.obj.map (inftyIncl S).op).hom x.1 _)
      (Eq.trans (congrArg₂ (· - ·) x.2
        (Eq.trans (congrArg
          (fun g : X.obj.obj ⟨LightProfinite.of (OnePoint ℕ × S)⟩ ⟶ X.obj.obj ⟨S⟩ => g x.1)
          (Eq.symm (X.obj.map_comp (shiftProd S).op (inftyIncl S).op))) x.2))
        (sub_self 0))⟩

/-- A light condensed abelian group is solid over `ℤ_■` when `1 - shift*` is bijective on
null-sequences parameterized by every light profinite space `S` (Clausen–Scholze). -/
def IsSolidAb (X : LightCondAdd) : Prop :=
  ∀ S : LightProfinite.{0}, Function.Bijective (oneSubShift X S)

/-- A condensed `R_cond`-module `X` is `A`-complete (a solid `A`-module) with respect to
`(measure, dirac)` if every `S`-section extends uniquely along `dirac S` to a morphism
`measure S → X`. -/
def IsComplete {R_cond : LightCondRing}
    (measure : LightProfinite.{0} → CondMod R_cond)
    (dirac : ∀ S : LightProfinite.{0}, (measure S).ab.obj.obj ⟨S⟩)
    (X : CondMod R_cond) : Prop :=
  ∀ S : LightProfinite.{0},
    Function.Bijective (fun φ : CondModHom (measure S) X => φ.toHom.hom.app ⟨S⟩ (dirac S))

/-- A solid analytic ring over a light condensed commutative ring `R_cond`. -/
structure SolidAnalyticRing (R_cond : LightCondRing) where
  measure : LightProfinite.{0} → CondMod R_cond
  measureMap : ∀ {S T : LightProfinite.{0}}, (S ⟶ T) → CondModHom (measure S) (measure T)
  measureMap_id : ∀ S, measureMap (𝟙 S) = CondModHom.id (measure S)
  measureMap_comp : ∀ {S T U : LightProfinite.{0}} (f : S ⟶ T) (g : T ⟶ U),
    measureMap (f ≫ g) = (measureMap g).comp (measureMap f)
  measure_empty : ∀ U : LightProfinite.{0}ᵒᵖ,
    Subsingleton ((measure (LightProfinite.of PEmpty)).ab.obj.obj U)
  measure_coprod : ∀ (S₁ S₂ : LightProfinite.{0}) (U : LightProfinite.{0}ᵒᵖ),
    Function.Bijective (fun p : (measure S₁).ab.obj.obj U × (measure S₂).ab.obj.obj U =>
      (measureMap (sumInl S₁ S₂)).toHom.hom.app U p.1 +
        (measureMap (sumInr S₁ S₂)).toHom.hom.app U p.2)
  dirac : ∀ S : LightProfinite.{0}, (measure S).ab.obj.obj ⟨S⟩
  dirac_nat : ∀ {S T : LightProfinite.{0}} (f : S ⟶ T),
    (measureMap f).toHom.hom.app ⟨S⟩ (dirac S) = (measure T).ab.obj.map f.op (dirac T)
  ptIso : CondModIso (measure (LightProfinite.of PUnit)) (selfCondMod R_cond)
  ptIso_dirac :
    ptIso.hom.toHom.hom.app ⟨LightProfinite.of PUnit⟩ (dirac (LightProfinite.of PUnit)) =
      selfCondModOne R_cond
  measure_complete : ∀ T : LightProfinite.{0}, IsComplete measure dirac (measure T)
  measure_solid_Z : ∀ T : LightProfinite.{0}, IsSolidAb (measure T).ab

/-- Predicate that a condensed module is `A`-complete (a solid `A`-module). -/
def SolidAnalyticRing.IsComplete {R_cond : LightCondRing}
    (A : SolidAnalyticRing R_cond) (X : CondMod R_cond) : Prop :=
  OMA.S_mo_499265.IsComplete A.measure A.dirac X

/-- A morphism `f : M → Z` kills the ideal `J ⊆ R` sectionwise. -/
def KillsIdeal {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (J : Ideal R) {M Z : CondMod (condensifyRing R)} (f : CondModHom M Z) : Prop :=
  ∀ (S : LightProfinite.{0}ᵒᵖ) (a : R), a ∈ J → ∀ x : M.ab.obj.obj S,
    f.toHom.hom.app S (M.act S (constSection R S a) x) = 0

/-- Universal property of the quotient condensed module `Q ≅ M / I^k M`. -/
def IsAdicQuotient {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (I : Ideal R) (k : ℕ) (M Q : CondMod (condensifyRing R)) (q : CondModHom M Q) : Prop :=
  KillsIdeal (I ^ k) q ∧
    ∀ (Z : CondMod (condensifyRing R)) (f : CondModHom M Z),
      KillsIdeal (I ^ k) f → ∃! g : CondModHom Q Z, g.comp q = f

/-- Universal property of the `I`-adic completion `Mhat = lim_k (M / I^k M)` of `M`
in light condensed `R_cond`-modules, with canonical map `ι : M → Mhat`. -/
def IsAdicCompletion {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (I : Ideal R) (M : CondMod (condensifyRing R))
    (Q : ℕ → CondMod (condensifyRing R))
    (q : ∀ k, CondModHom M (Q k))
    (π : ∀ k, CondModHom (Q (k + 1)) (Q k))
    (Mhat : CondMod (condensifyRing R))
    (p : ∀ k, CondModHom Mhat (Q k))
    (ι : CondModHom M Mhat) : Prop :=
  (∀ k, IsAdicQuotient I k M (Q k) (q k)) ∧
  (∀ k, (π k).comp (q (k + 1)) = q k) ∧
  (∀ k, (π k).comp (p (k + 1)) = p k) ∧
  (∀ k, (p k).comp ι = q k) ∧
  ∀ (Z : CondMod (condensifyRing R)) (g : ∀ k, CondModHom Z (Q k)),
    (∀ k, (π k).comp (g (k + 1)) = g k) →
    ∃! h : CondModHom Z Mhat, ∀ k, (p k).comp h = g k

/-- `M` is `I`-adically separated if every section vanishing in all quotients `M / I^k M`
is zero (equivalently, the completion map `ι : M → Mhat` is a monomorphism). -/
def IsAdicallySeparated {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (M : CondMod (condensifyRing R))
    (Q : ℕ → CondMod (condensifyRing R))
    (q : ∀ k, CondModHom M (Q k)) : Prop :=
  ∀ (S : LightProfinite.{0}ᵒᵖ) (x : M.ab.obj.obj S),
    (∀ k : ℕ, (q k).toHom.hom.app S x = 0) → x = 0

/-- MathOverflow 499265: for every `I`-adically complete ring `R` (with `I` finitely
generated and `R` carrying the `I`-adic topology), every solid analytic ring `A` over
`condensifyRing R`, every `I`-adically separated condensed `R_cond`-module `M` with
`I`-adic completion `Mhat`, and every solid `A`-module `X`, is the natural restriction
map `Hom(Mhat, X) → Hom(M, X)` bijective? -/
theorem main :
    ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      (I : Ideal R), I.FG → IsAdicComplete I R → IsAdic I →
      ∀ (A : SolidAnalyticRing (condensifyRing R))
        (M : CondMod (condensifyRing R))
        (Q : ℕ → CondMod (condensifyRing R))
        (q : ∀ k, CondModHom M (Q k))
        (π : ∀ k, CondModHom (Q (k + 1)) (Q k))
        (Mhat : CondMod (condensifyRing R))
        (p : ∀ k, CondModHom Mhat (Q k))
        (ι : CondModHom M Mhat),
        IsAdicCompletion I M Q q π Mhat p ι →
        IsAdicallySeparated M Q q →
        ∀ (X : CondMod (condensifyRing R)),
          A.IsComplete X →
          Function.Bijective (fun f : CondModHom Mhat X => f.comp ι) := by
  sorry

end OMA.S_mo_499265
