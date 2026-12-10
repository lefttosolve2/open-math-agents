import Mathlib

/-!
# MathOverflow 381157: Universal geometric equivalences of Deligne-Mumford stacks

Let `f : X ⟶ Y` be a morphism of Deligne-Mumford stacks. We say that `f` is a
*geometric equivalence* if the induced morphism on small étale topoi is an equivalence,
and a *universal geometric equivalence* if for every morphism `A ⟶ Y` from an affine
scheme `A`, the projection `X ×_Y A ⟶ A` is a geometric equivalence on small étale topoi.

We formalize the question of whether every universal geometric equivalence of
Deligne-Mumford stacks is an affine morphism (Stacks Project Tags 003R, 026F, 03YO,
044V, 06NU, 06TI).
-/

universe u

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite

namespace OMA.S_mo_381157

/-- A category `𝒳` over `Scheme.{u}` via `p : 𝒳 ⥤ Scheme.{u}` is fibered in groupoids
(Stacks Project Tag 003R): every scheme morphism into `p.obj x` admits a lift, and
every morphism in `𝒳` is strongly cartesian. -/
structure IsFiberedInGroupoids {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) : Prop where
  exists_lift : ∀ {x : 𝒳} {T : Scheme.{u}} (h : T ⟶ p.obj x),
    ∃ (x' : 𝒳) (φ : x' ⟶ x), IsHomLift p h φ
  cartesian : ∀ {a b c : 𝒳} (φ : a ⟶ c) (ψ : b ⟶ c) (g : p.obj a ⟶ p.obj b),
    g ≫ p.map ψ = p.map φ → ∃! χ : a ⟶ b, IsHomLift p g χ ∧ χ ≫ ψ = φ

/-- A category fibered in groupoids `p : 𝒳 ⥤ Scheme.{u}` is a stack for the étale
topology (Stacks Project Tag 026F): morphisms satisfy étale descent (prestack), and
every étale descent datum of objects is effective. -/
structure IsEtaleStack {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) : Prop extends IsFiberedInGroupoids p where
  hom_unique : ∀ {S : Scheme.{u}} {x y : 𝒳}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (xi : 𝒰.I₀ → 𝒳) (π : ∀ i, xi i ⟶ x),
    (∀ i, IsHomLift p (𝒰.f i) (π i)) →
    ∀ (α β : x ⟶ y), IsHomLift p (𝟙 S) α → IsHomLift p (𝟙 S) β →
      (∀ i, π i ≫ α = π i ≫ β) → α = β
  hom_glue : ∀ {S : Scheme.{u}} {x y : 𝒳}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (xi : 𝒰.I₀ → 𝒳) (π : ∀ i, xi i ⟶ x),
    (∀ i, IsHomLift p (𝒰.f i) (π i)) →
    ∀ (αi : ∀ i, xi i ⟶ y),
      (∀ i, IsHomLift p (𝒰.f i) (αi i)) →
      (∀ (i j : 𝒰.I₀) (z : 𝒳) (a : z ⟶ xi i) (b : z ⟶ xi j),
        a ≫ π i = b ≫ π j → a ≫ αi i = b ≫ αi j) →
      ∃ α : x ⟶ y, IsHomLift p (𝟙 S) α ∧ ∀ i, π i ≫ α = αi i
  obj_glue : ∀ {S : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (xi : 𝒰.I₀ → 𝒳) (_ : ∀ i, p.obj (xi i) = 𝒰.X i)
    (xij : 𝒰.I₀ → 𝒰.I₀ → 𝒳)
    (a : ∀ i j, xij i j ⟶ xi i) (b : ∀ i j, xij i j ⟶ xi j),
    (∀ i j, IsHomLift p (pullback.fst (𝒰.f i) (𝒰.f j)) (a i j)) →
    (∀ i j, IsHomLift p (pullback.snd (𝒰.f i) (𝒰.f j)) (b i j)) →
    (∀ (i j k : 𝒰.I₀) (z : 𝒳) (u₁₂ : z ⟶ xij i j) (u₂₃ : z ⟶ xij j k) (u₁₃ : z ⟶ xij i k),
      u₁₂ ≫ a i j = u₁₃ ≫ a i k →
      u₁₂ ≫ b i j = u₂₃ ≫ a j k →
      p.map (u₂₃ ≫ b j k) = p.map (u₁₃ ≫ b i k) →
      u₂₃ ≫ b j k = u₁₃ ≫ b i k) →
    ∃ (x₀ : 𝒳) (π : ∀ i, xi i ⟶ x₀),
      p.obj x₀ = S ∧ (∀ i, IsHomLift p (𝒰.f i) (π i)) ∧ ∀ i j, a i j ≫ π i = b i j ≫ π j

/-- An object `w : 𝒳` with morphisms `q₁ : w ⟶ c` and `q₂ : w ⟶ d` is a surjective étale
scheme presentation of the 2-fiber product `c ×_𝒳 d` (representing it as an algebraic
space; Stacks Project Tags 025Y, 045G): every pullback along a test object `x` with
`(φ : x ⟶ c, ψ : x ⟶ d)` is represented by a scheme `z` which is étale and surjective
over `x`. -/
def IsAlgSpaceFiberProdPres {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) (c d w : 𝒳) (q₁ : w ⟶ c) (q₂ : w ⟶ d) : Prop :=
  ∀ (x : 𝒳) (φ : x ⟶ c) (ψ : x ⟶ d),
    ∃ (z : 𝒳) (r₁ : z ⟶ w) (r₂ : z ⟶ x),
      Etale (p.map r₂) ∧ Surjective (p.map r₂) ∧
      r₁ ≫ q₁ = r₂ ≫ φ ∧ r₁ ≫ q₂ = r₂ ≫ ψ ∧
      ∀ (y : 𝒳) (s₁ : y ⟶ w) (s₂ : y ⟶ x),
        s₁ ≫ q₁ = s₂ ≫ φ → s₁ ≫ q₂ = s₂ ≫ ψ →
          ∃! k : y ⟶ z, k ≫ r₁ = s₁ ∧ k ≫ r₂ = s₂

/-- An object `c : 𝒳` represents an étale 1-morphism `p.obj c ⟶ 𝒳` (Stacks Project
Tag 04X0) if for every `d : 𝒳`, the 2-fiber product `c ×_𝒳 d` admits a surjective étale
scheme presentation `w` whose projection `p.map q₂ : p.obj w ⟶ p.obj d` is étale. -/
def IsEtaleObj {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) (c : 𝒳) : Prop :=
  ∀ d : 𝒳, ∃ (w : 𝒳) (q₁ : w ⟶ c) (q₂ : w ⟶ d),
    IsAlgSpaceFiberProdPres p c d w q₁ q₂ ∧ Etale (p.map q₂)

/-- An object `c : 𝒳` represents a surjective étale 1-morphism `p.obj c ⟶ 𝒳` if for
every `d : 𝒳`, the 2-fiber product `c ×_𝒳 d` admits a surjective étale scheme
presentation `w` whose projection `p.map q₂ : p.obj w ⟶ p.obj d` is étale and
surjective. -/
def IsSurjEtaleObj {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) (c : 𝒳) : Prop :=
  ∀ d : 𝒳, ∃ (w : 𝒳) (q₁ : w ⟶ c) (q₂ : w ⟶ d),
    IsAlgSpaceFiberProdPres p c d w q₁ q₂ ∧ Etale (p.map q₂) ∧ Surjective (p.map q₂)

/-- A Deligne-Mumford stack (Stacks Project Tag 03YO): an étale stack in groupoids over
`Scheme.{u}` whose diagonal is representable by algebraic spaces and which admits a
surjective étale presentation from a scheme. -/
structure IsDeligneMumford {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) : Prop extends IsEtaleStack p where
  diag_algSpace : ∀ c d : 𝒳, ∃ (w : 𝒳) (q₁ : w ⟶ c) (q₂ : w ⟶ d),
    IsAlgSpaceFiberProdPres p c d w q₁ q₂
  exists_atlas : ∃ u : 𝒳, IsSurjEtaleObj p u

/-- The small étale category `𝒳_ét` of a Deligne-Mumford stack `p : 𝒳 ⥤ Scheme.{u}`
(Stacks Project Tag 06NU): the full subcategory of `𝒳` on objects representing étale
1-morphisms from schemes to `𝒳`. -/
abbrev SmallEtale {𝒳 : Type (u + 1)} [Category.{u} 𝒳] (p : 𝒳 ⥤ Scheme.{u}) :=
  ObjectProperty.FullSubcategory (IsEtaleObj p)

/-- The small étale precoverage on `SmallEtale p`: presieves `R` on `u` whose arrows
induce étale scheme morphisms `p.map α` that jointly cover `p.obj u.obj`. -/
def smallEtalePrecoverage {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) : Precoverage (SmallEtale p) where
  coverings u := {R : Presieve u |
    (∀ ⦃v : SmallEtale p⦄ ⦃α : v ⟶ u⦄, R α → Etale (p.map α.hom)) ∧
    ∀ x : p.obj u.obj, ∃ (v : SmallEtale p) (α : v ⟶ u) (y : p.obj v.obj),
      R α ∧ p.map α.hom y = x}

/-- The small étale Grothendieck topology on `SmallEtale p` (Stacks Project Tag 06NU). -/
abbrev smallEtaleTopology {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Scheme.{u}) : GrothendieckTopology (SmallEtale p) :=
  (smallEtalePrecoverage p).toGrothendieck

/-- The projection `CostructuredArrow f yA ⥤ Scheme.{u}` of the 2-fiber product
`𝒳 ×_𝒴 (pY.obj yA)`. -/
abbrev fiberProdProj {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) (yA : 𝒴) :
    CostructuredArrow f yA ⥤ Scheme.{u} :=
  CostructuredArrow.proj f yA ⋙ f ⋙ pY

/-- The structure functor `CostructuredArrow f yA ⥤ Over (pY.obj yA)` of the 2-fiber
product `𝒳 ×_𝒴 (pY.obj yA)` over the base scheme `pY.obj yA`. -/
def fiberProdProjOver {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) (yA : 𝒴) :
    CostructuredArrow f yA ⥤ Over (pY.obj yA) where
  obj c := Over.mk (pY.map c.hom)
  map {_ c₂} φ := Over.homMk (pY.map (f.map φ.left))
    ((pY.map_comp (f.map φ.left) c₂.hom).symm.trans (congrArg pY.map (CostructuredArrow.w φ)))
  map_id c := Over.OverMorphism.ext ((congrArg pY.map (f.map_id c.left)).trans (pY.map_id _))
  map_comp φ ψ := Over.OverMorphism.ext
    ((congrArg pY.map (f.map_comp φ.left ψ.left)).trans (pY.map_comp _ _))

/-- Pullback of a representable presheaf `V : (pY.obj yA).Etale` to the small étale site
of `𝒳 ×_𝒴 (pY.obj yA)`. -/
def pullbackRep {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) (yA : 𝒴) :
    (pY.obj yA).Etale ⥤ ((SmallEtale (fiberProdProj pY f yA))ᵒᵖ ⥤ Type (u + 1)) :=
  MorphismProperty.Over.forget @Etale ⊤ (pY.obj yA) ⋙
    yoneda ⋙
    ((whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u}) ⋙
    ((whiskeringLeft _ _ _).obj (ObjectProperty.ι _ ⋙ fiberProdProjOver pY f yA).op)

/-- The canonical pushforward on presheaves along `𝒳 ×_𝒴 (pY.obj yA) ⟶ pY.obj yA`
(Stacks Project Tag 06TI): `(f_* ℱ)(V) = Hom(h_{V, 𝒳_A}, ℱ)`. -/
def pushforwardPSh {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) (yA : 𝒴) :
    ((SmallEtale (fiberProdProj pY f yA))ᵒᵖ ⥤ Type (u + 1)) ⥤
      ((pY.obj yA).Etaleᵒᵖ ⥤ Type (u + 1)) :=
  yoneda ⋙ (whiskeringLeft _ _ _).obj (pullbackRep pY f yA).op

/-- The projection `𝒳 ×_𝒴 (pY.obj yA) ⟶ pY.obj yA` is a geometric equivalence on small
étale topoi if the canonical pushforward functor on small étale sheaves exists and is an
equivalence of categories. -/
def IsGeometricEquivBase {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) (yA : 𝒴) : Prop :=
  ∃ fStar : Sheaf (smallEtaleTopology (fiberProdProj pY f yA)) (Type (u + 1)) ⥤
      Sheaf (Scheme.smallEtaleTopology (pY.obj yA)) (Type (u + 1)),
    Nonempty (fStar ⋙ sheafToPresheaf _ _ ≅
      sheafToPresheaf _ _ ⋙ pushforwardPSh pY f yA) ∧
    fStar.IsEquivalence

/-- A morphism `f : 𝒳 ⥤ 𝒴` of Deligne-Mumford stacks over `Scheme.{u}` is a universal
geometric equivalence if for every morphism `A ⟶ 𝒴` from an affine scheme `A` (given via
2-Yoneda by an object `yA : 𝒴` with `IsAffine (pY.obj yA)`), the projection
`𝒳 ×_𝒴 A ⟶ A` is a geometric equivalence on small étale topoi. -/
def IsUniversalGeometricEquiv {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) : Prop :=
  ∀ (yA : 𝒴), IsAffine (pY.obj yA) → IsGeometricEquivBase pY f yA

/-- A morphism `f : 𝒳 ⥤ 𝒴` of stacks over `Scheme.{u}` is an affine morphism
(Stacks Project Tag 044V / 041V) if for every affine scheme `A` and morphism `A ⟶ 𝒴`
(given by `yA : 𝒴` with `IsAffine (pY.obj yA)`), the 2-fiber product `𝒳 ×_𝒴 A` is
representable by an affine scheme (equivalently, `CostructuredArrow f yA` admits a
terminal object lying over an affine scheme). -/
def IsAffineStackMorphism {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴) : Prop :=
  ∀ (yA : 𝒴), IsAffine (pY.obj yA) →
    ∃ c : CostructuredArrow f yA,
      Nonempty (IsTerminal c) ∧ IsAffine ((fiberProdProj pY f yA).obj c)

/-- Every universal geometric equivalence between Deligne-Mumford stacks is an affine
morphism. -/
theorem main :
    ∀ {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
      (pX : 𝒳 ⥤ Scheme.{u}) (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴),
      f ⋙ pY = pX →
      IsDeligneMumford pX →
      IsDeligneMumford pY →
      IsUniversalGeometricEquiv pY f →
      IsAffineStackMorphism pY f := by
  sorry

end OMA.S_mo_381157
