import Mathlib

/-!
# Projectivization of cokernel of 2-term-Koszul-like morphism depends only on certain simple data?

Source: https://mathoverflow.net/questions/377232

Let `X` be a scheme and `D ⊂ X` an effective Cartier divisor on `X` with associated invertible sheaf
`𝒪_X(D)` and canonical section `𝒪_X ⟶ 𝒪_X(D)` (`t ↦ t`). For any line bundle `ℒ ∈ Pic(X)` and any
global section `s ∈ Γ(X, ℒ)`, define
`Y(ℒ, s) := Proj_X Sym Coker(𝒪_X →^{t ↦ t s ⊕ t} ℒ ⊕ 𝒪_X(D))`.

If `ℒ' ∈ Pic(X)`, `s' ∈ Γ(X, ℒ')`, and `ϕ : ℒ|_D ≃ ℒ'|_D` is an isomorphism such that
`ϕ(s|_D) = s'|_D`, does there exist a (canonical) isomorphism `Y(ℒ, s) ≃ Y(ℒ', s')` compatible with
the projections to `X`?
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.S_mo_377232

/-- The structure sheaf `𝒪_X` of a scheme `X` viewed as an `𝒪_X`-module. -/
noncomputable abbrev structModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- An `𝒪_X`-module `L` is a line bundle (invertible sheaf, defining a class in `Pic(X)`) if every
point of `X` has an open neighborhood `U` on which `L|_U ≅ 𝒪_U`. -/
def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (L.restrict U.ι ≅ structModule (U : Scheme.{u}))

/-- The `𝒪_X`-module morphism `𝒪_X ⟶ L` (`t ↦ t • s`) defined by a global section
`s ∈ L.sections` (`= Γ(X, L)`). -/
noncomputable def sectionHom {X : Scheme.{u}} {L : X.Modules} (s : L.sections) :
    structModule X ⟶ L :=
  L.unitHomEquiv.symm s

/-- An effective Cartier divisor `D ⊂ X` on a scheme `X`, given by its closed immersion
`ι : divisor ↪ X`, its associated invertible sheaf `𝒪_X(D)` (`lineBundle`), and its canonical
inclusion `𝒪_X ⟶ 𝒪_X(D)` (`canonicalHom`, written `t ↦ t`), characterized by the canonical short
exact sequence `0 → 𝒪_X → 𝒪_X(D) → ι_*(𝒪_X(D)|_D) → 0`. -/
structure EffectiveCartierDivisor (X : Scheme.{u}) where
  /-- The underlying closed subscheme `D`. -/
  divisor : Scheme.{u}
  /-- The closed immersion `D ↪ X`. -/
  ι : divisor ⟶ X
  /-- `ι` is a closed immersion of schemes. -/
  isClosedImmersion : IsClosedImmersion ι
  /-- The associated invertible sheaf `𝒪_X(D)`. -/
  lineBundle : X.Modules
  /-- `𝒪_X(D)` is a line bundle on `X`. -/
  isLineBundle : IsLineBundle lineBundle
  /-- The canonical inclusion `𝒪_X ⟶ 𝒪_X(D)` (`t ↦ t`). -/
  canonicalHom : structModule X ⟶ lineBundle
  /-- The composition `𝒪_X ⟶ 𝒪_X(D) ⟶ ι_*(𝒪_X(D)|_D)` with the restriction unit vanishes. -/
  comp_unit_zero :
    canonicalHom ≫ (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app lineBundle = 0
  /-- Exactness of `0 → 𝒪_X → 𝒪_X(D) → ι_*(𝒪_X(D)|_D) → 0` (equivalently, `canonicalHom` is locally
  multiplication by a nonzerodivisor cutting out the ideal sheaf of `D`). -/
  shortExact :
    (ShortComplex.mk canonicalHom
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app lineBundle)
      comp_unit_zero).ShortExact

/-- The restriction `ℒ|_D = ι^* ℒ` of an `𝒪_X`-module `ℒ` to `D`. -/
noncomputable def restrictToDivisor {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) : D.divisor.Modules :=
  (Scheme.Modules.pullback D.ι).obj L

/-- The pullback `s|_D : ι^* 𝒪_X ⟶ ℒ|_D` of a global section `s ∈ Γ(X, ℒ)` to `D` (corresponding to
a global section in `Γ(D, ℒ|_D)` under the canonical isomorphism `ι^* 𝒪_X ≅ 𝒪_D`). -/
noncomputable def restrictSection {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (s : L.sections) :
    (Scheme.Modules.pullback D.ι).obj (structModule X) ⟶ restrictToDivisor D L :=
  (Scheme.Modules.pullback D.ι).map (sectionHom s)

/-- The cokernel `Coker(𝒪_X →^{t ↦ t s ⊕ t} ℒ ⊕ 𝒪_X(D))` of the 2-term-Koszul-like morphism
attached to `(D, ℒ, s)`. -/
noncomputable def koszulCoker {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) : X.Modules :=
  cokernel (biprod.lift (sectionHom s) D.canonicalHom)

/-- Pullback of a morphism `q : π^* E ⟶ O1` along a morphism `g : T ⟶ Y` satisfying `h : g ≫ π = f`,
yielding a morphism `f^* E ⟶ g^* O1`. -/
noncomputable def pullbackQuotHom {X Y T : Scheme.{u}} {E : X.Modules}
    {π : Y ⟶ X} {O1 : Y.Modules} (q : (Scheme.Modules.pullback π).obj E ⟶ O1)
    {f : T ⟶ X} (g : T ⟶ Y) (h : g ≫ π = f) :
    (Scheme.Modules.pullback f).obj E ⟶ (Scheme.Modules.pullback g).obj O1 :=
  (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
    (Scheme.Modules.pullbackComp g π).inv.app E ≫
    (Scheme.Modules.pullback g).map q

/-- The relative projectivization `Proj_X(Sym E)` of a quasi-coherent `𝒪_X`-module `E` (EGA II,
Thm. 4.2.3; Stacks Tag 01OA): a scheme `scheme` with projection `π : scheme ⟶ X` and tautological
line-bundle quotient `tautQuot : π^* E ↠ twistingSheaf` universally representing isomorphism
classes of line-bundle quotients of pullbacks of `E`. -/
structure RelativeProjSym {X : Scheme.{u}} (E : X.Modules) where
  /-- The underlying scheme `Proj_X(Sym E)`. -/
  scheme : Scheme.{u}
  /-- The structure morphism `Proj_X(Sym E) ⟶ X`. -/
  π : scheme ⟶ X
  /-- The tautological twisting line bundle `𝒪(1)`. -/
  twistingSheaf : scheme.Modules
  /-- `𝒪(1)` is a line bundle. -/
  isLineBundle_twistingSheaf : IsLineBundle twistingSheaf
  /-- The tautological quotient `π^* E ↠ 𝒪(1)`. -/
  tautQuot : (Scheme.Modules.pullback π).obj E ⟶ twistingSheaf
  /-- `tautQuot` is an epimorphism of sheaves of modules. -/
  epi_tautQuot : Epi tautQuot
  /-- Universal property of `Proj_X(Sym E)`: for every `X`-scheme `f : T ⟶ X` and every epimorphism
  `q : f^* E ↠ Q` onto a line bundle `Q` on `T`, there exists a unique morphism `g : T ⟶ scheme`
  over `X` pulling `tautQuot` back to `q` up to isomorphism of `Q`. -/
  existsUnique_lift :
    ∀ (T : Scheme.{u}) (f : T ⟶ X) (Q : T.Modules), IsLineBundle Q →
      ∀ q : (Scheme.Modules.pullback f).obj E ⟶ Q, Epi q →
        ∃! g : T ⟶ scheme, ∃ (h : g ≫ π = f)
          (α : (Scheme.Modules.pullback g).obj twistingSheaf ≅ Q),
          pullbackQuotHom tautQuot g h ≫ α.hom = q

theorem main :
    (∀ (X : Scheme.{u}) (D : EffectiveCartierDivisor X)
        (L : X.Modules), IsLineBundle L →
        ∀ s : L.sections,
          Nonempty (RelativeProjSym (koszulCoker D L s))) ∧
    (∀ (X : Scheme.{u}) (D : EffectiveCartierDivisor X),
      ∃ canonIso :
        ∀ {L L' : X.Modules} (_ : IsLineBundle L) (_ : IsLineBundle L')
          (s : L.sections) (s' : L'.sections)
          (φ : restrictToDivisor D L ≅ restrictToDivisor D L'),
          restrictSection D s ≫ φ.hom = restrictSection D s' →
          ∀ (Y : RelativeProjSym (koszulCoker D L s))
            (Y' : RelativeProjSym (koszulCoker D L' s')),
            Y.scheme ≅ Y'.scheme,
        (∀ {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
            (s : L.sections) (s' : L'.sections)
            (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
            (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
            (Y : RelativeProjSym (koszulCoker D L s))
            (Y' : RelativeProjSym (koszulCoker D L' s')),
            (canonIso hL hL' s s' φ hφ Y Y').hom ≫ Y'.π = Y.π) ∧
        (∀ {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
            (Y : RelativeProjSym (koszulCoker D L s)),
            canonIso hL hL s s (Iso.refl _) (Category.comp_id _) Y Y = Iso.refl Y.scheme) ∧
        (∀ {L₁ L₂ L₃ : X.Modules}
            (hL₁ : IsLineBundle L₁) (hL₂ : IsLineBundle L₂) (hL₃ : IsLineBundle L₃)
            (s₁ : L₁.sections) (s₂ : L₂.sections) (s₃ : L₃.sections)
            (φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂)
            (φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃)
            (hφ₁ : restrictSection D s₁ ≫ φ₁.hom = restrictSection D s₂)
            (hφ₂ : restrictSection D s₂ ≫ φ₂.hom = restrictSection D s₃)
            (hφ₁₂ : restrictSection D s₁ ≫ (φ₁ ≪≫ φ₂).hom = restrictSection D s₃)
            (Y₁ : RelativeProjSym (koszulCoker D L₁ s₁))
            (Y₂ : RelativeProjSym (koszulCoker D L₂ s₂))
            (Y₃ : RelativeProjSym (koszulCoker D L₃ s₃)),
            canonIso hL₁ hL₃ s₁ s₃ (φ₁ ≪≫ φ₂) hφ₁₂ Y₁ Y₃ =
              canonIso hL₁ hL₂ s₁ s₂ φ₁ hφ₁ Y₁ Y₂ ≪≫ canonIso hL₂ hL₃ s₂ s₃ φ₂ hφ₂ Y₂ Y₃)) := by
  sorry

end OMA.S_mo_377232
