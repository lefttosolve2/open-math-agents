import Mathlib

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace OMA.S_mo_362480

/-!
# Grassmannian of vector bundles with determinant being a square (MathOverflow 362480)

Given natural numbers `n` and `r` (`1 ≤ n ≤ r`), consider the contravariant moduli functor `F`
sending a scheme `X` to isomorphism classes of data `(E, p, L, θ)` where:
- `E` is a vector bundle (locally free `𝒪_X`-module) of rank `n` on `X`,
- `p : 𝒪_X^⊕r ⟶ E` is an epimorphism of `𝒪_X`-modules (`𝒪_X^⊕r → E → 0`),
- `L ∈ Pic(X)` is a line bundle (locally free `𝒪_X`-module of rank `1`) on `X`, and
- `θ : det(E) ≅ L ⊗_{𝒪_X} L` is an isomorphism from `det(E) = ⋀^n E` to `L ⊗_{𝒪_X} L`.

Question (Nanjun Yang): Is `F` representable by a scheme?
-/

/-- The structure sheaf ring `𝒪_X(U)` viewed as a `RingCat` object carries its canonical
commutative ring structure. -/
noncomputable instance instCommRingRingCatSheafObj (X : Scheme.{0}) (U : X.Opens) :
    CommRing (X.ringCatSheaf.obj.obj (op U)) :=
  inferInstanceAs (CommRing Γ(X, U))

/-- The standard free `𝒪_X`-module `𝒪_X^⊕k` of rank `k` on a scheme `X`. -/
noncomputable def freeMod (X : Scheme.{0}) (k : ℕ) : X.Modules :=
  SheafOfModules.free (Fin k)

/-- The `i`-th standard basis section `e_i ∈ Γ(𝒪_X^⊕k, U)` on an open subset `U ⊆ X`. -/
noncomputable def freeBasis (X : Scheme.{0}) (k : ℕ) (i : Fin k) (U : X.Opens) :
    (freeMod X k).val.obj (op U) :=
  (SheafOfModules.freeHomEquiv (freeMod X k) (𝟙 (freeMod X k)) i).val (op U)

/-- An `𝒪_X`-module `E` is a vector bundle (locally free sheaf) of rank `n` if every point of `X`
admits an open neighborhood `U` on which `E|_U ≅ 𝒪_U^⊕n`. -/
def IsVectorBundleOfRank (X : Scheme.{0}) (n : ℕ) (E : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅ freeMod U.toScheme n)

/-- An `𝒪_X`-module `L` is a line bundle (`L ∈ Pic(X)`) if it is locally free of rank `1`. -/
def IsLineBundle (X : Scheme.{0}) (L : X.Modules) : Prop :=
  IsVectorBundleOfRank X 1 L

/-- Presheaf tensor product `M₁ ⊗^{\mathrm{pre}} M₂` of two `𝒪_X`-modules. -/
noncomputable def tensorPresheaf (X : Scheme.{0}) (M₁ M₂ : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M₁.val M₂.val

/-- The tensor product `M₁ ⊗_{𝒪_X} M₂` of two `𝒪_X`-modules (sheafification of the presheaf
tensor product). -/
noncomputable def tensorMod (X : Scheme.{0}) (M₁ M₂ : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (tensorPresheaf X M₁ M₂)

/-- Functoriality `f₁ ⊗ f₂ : M₁ ⊗_{𝒪_X} M₂ ⟶ N₁ ⊗_{𝒪_X} N₂` of `𝒪_X`-module tensor product. -/
noncomputable def tensorModHom (X : Scheme.{0}) {M₁ M₂ N₁ N₂ : X.Modules}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) :
    tensorMod X M₁ M₂ ⟶ tensorMod X N₁ N₂ :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f₁.val f₂.val)

/-- Canonical pure-tensor section `m₁ ⊗ m₂ ∈ Γ(M₁ ⊗_{𝒪_X} M₂, U)` for `m₁ ∈ Γ(M₁, U)` and
`m₂ ∈ Γ(M₂, U)`. -/
noncomputable def tensorSection (X : Scheme.{0}) (M₁ M₂ : X.Modules) (U : X.Opens)
    (m₁ : M₁.val.obj (op U)) (m₂ : M₂.val.obj (op U)) :
    (tensorMod X M₁ M₂).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (tensorPresheaf X M₁ M₂)).app (op U)
    (m₁ ⊗ₜ[X.ringCatSheaf.obj.obj (op U)] m₂)

/-- An isomorphism `θ : det(E) ≅ N` from the determinant `det(E) = ⋀^n_{𝒪_X} E` of a rank-`n`
vector bundle `E` to an `𝒪_X`-module `N`, given by a natural system of `𝒪_X(U)`-alternating
`n`-linear maps `E(U)^n → N(U)` whose induced `𝒪_X(U)`-linear maps `⋀^n E(U) ⟶ N(U)` are
isomorphisms on all open subsets of a local trivializing cover of `X`. -/
structure DetIso (X : Scheme.{0}) (n : ℕ) (E N : X.Modules) where
  app : ∀ U : X.Opens, (E.val.obj (op U)).AlternatingMap (N.val.obj (op U)) n
  naturality : ∀ {U V : X.Opens} (i : V ⟶ U) (v : Fin n → E.val.obj (op U)),
    (app V) (fun j => E.val.map i.op (v j)) =
      N.val.map i.op ((app U) v)
  isLocalIso : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
    ∀ {U : X.Opens}, U ≤ W →
      IsIso (ModuleCat.exteriorPower.desc (app U))

/-- A datum in `F(X)`: a rank-`n` vector bundle quotient `p : 𝒪_X^⊕r ↠ E` together with a line
bundle `L ∈ Pic(X)` and an isomorphism `θ : det(E) ≅ L ⊗_{𝒪_X} L`. -/
structure SquareDetDatum (n r : ℕ) (X : Scheme.{0}) where
  E : X.Modules
  isVectorBundle_E : IsVectorBundleOfRank X n E
  p : freeMod X r ⟶ E
  epi_p : Epi p
  L : X.Modules
  isLineBundle_L : IsLineBundle X L
  θ : DetIso X n E (tensorMod X L L)

/-- Equivalence (isomorphism) of objects in `F(X)`: isomorphisms `α : E₁ ≅ E₂` with `p₁ ≫ α = p₂`
and `β : L₁ ≅ L₂` intertwining `θ₁` and `θ₂` via `det(α)` and `β ⊗ β`. -/
def DatumEquiv {n r : ℕ} {X : Scheme.{0}} (d₁ d₂ : SquareDetDatum n r X) : Prop :=
  ∃ (α : d₁.E ≅ d₂.E) (β : d₁.L ≅ d₂.L),
    d₁.p ≫ α.hom = d₂.p ∧
    ∀ (U : X.Opens) (v : Fin n → d₁.E.val.obj (op U)),
      (d₂.θ.app U) (fun j => α.hom.val.app (op U) (v j)) =
        (tensorModHom X β.hom β.hom).val.app (op U)
          ((d₁.θ.app U) v)

/-- The set `F(X)` of isomorphism classes of square-determinant quotient bundles on `X`. -/
def SquareDetClass (n r : ℕ) (X : Scheme.{0}) : Type 1 :=
  Quot (@DatumEquiv n r X)

/-- Pullback of a section `s ∈ Γ(M, U)` to `Γ(f^* M, f ⁻¹ᵁ U)` via the `f^* ⊣ f_*` adjunction
unit `M ⟶ f_* f^* M`. -/
noncomputable def pullbackSection {X Y : Scheme.{0}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (s : M.val.obj (op U)) :
    ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U)) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)) s

/-- `dX ∈ F(X)` is a pullback `f^* dY` of `dY ∈ F(Y)` along a scheme morphism `f : X ⟶ Y`. -/
def IsPullbackDatum {n r : ℕ} {X Y : Scheme.{0}} (f : X ⟶ Y)
    (dY : SquareDetDatum n r Y) (dX : SquareDetDatum n r X) : Prop :=
  ∃ (eE : (Scheme.Modules.pullback f).obj dY.E ≅ dX.E)
    (eL : (Scheme.Modules.pullback f).obj dY.L ≅ dX.L)
    (τ : tensorMod Y dY.L dY.L ⟶
      (Scheme.Modules.pushforward f).obj
        (tensorMod X ((Scheme.Modules.pullback f).obj dY.L)
          ((Scheme.Modules.pullback f).obj dY.L))),
    (∀ (U : Y.Opens) (i : Fin r),
      eE.hom.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f dY.E U
        (dY.p.val.app (op U) (freeBasis Y r i U))) =
        dX.p.val.app (op (f ⁻¹ᵁ U)) (freeBasis X r i (f ⁻¹ᵁ U))) ∧
    (∀ (U : Y.Opens) (a b : dY.L.val.obj (op U)),
      τ.val.app (op U) (tensorSection Y dY.L dY.L U a b) =
        tensorSection X ((Scheme.Modules.pullback f).obj dY.L)
          ((Scheme.Modules.pullback f).obj dY.L) (f ⁻¹ᵁ U)
          (pullbackSection f dY.L U a) (pullbackSection f dY.L U b)) ∧
    (∀ (U : Y.Opens) (v : Fin n → dY.E.val.obj (op U)),
      (dX.θ.app (f ⁻¹ᵁ U))
        (fun j => eE.hom.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f dY.E U (v j))) =
        (tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ U))
          (τ.val.app (op U) ((dY.θ.app U) v)))

/-- Pullback compatibility lifted to isomorphism classes `F(Y)` and `F(X)`. -/
def IsPullbackClass {n r : ℕ} {X Y : Scheme.{0}} (f : X ⟶ Y)
    (cY : SquareDetClass n r Y) (cX : SquareDetClass n r X) : Prop :=
  ∃ (dY : SquareDetDatum n r Y) (dX : SquareDetDatum n r X),
    Quot.mk DatumEquiv dY = cY ∧ Quot.mk DatumEquiv dX = cX ∧ IsPullbackDatum f dY dX

/-- The functor `F` of rank-`n` vector bundle quotients of `𝒪_X^⊕r` equipped with a square-root
line bundle isomorphism `θ : det(E) ≅ L ⊗ L` is representable by a scheme `M` if there is a
bijection `(X ⟶ M) ≃ F(X)` for every scheme `X`, natural with respect to pullback along all scheme
morphisms `f : X ⟶ Y`. -/
def IsRepresentableByScheme (n r : ℕ) : Prop :=
  ∃ (M : Scheme.{0}) (Φ : ∀ X : Scheme.{0}, (X ⟶ M) → SquareDetClass n r X),
    (∀ X : Scheme.{0}, Function.Bijective (Φ X)) ∧
    ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ M),
      IsPullbackClass f (Φ Y g) (Φ X (f ≫ g))

/-- Is the functor `F` of rank-`n` vector bundle quotients of `𝒪_X^⊕r` with determinant isomorphic
to the tensor square of a line bundle (`1 ≤ n ≤ r`) representable by a scheme? -/
theorem main : ∀ (n r : ℕ), 1 ≤ n → n ≤ r → IsRepresentableByScheme n r := by
  sorry

end OMA.S_mo_362480
