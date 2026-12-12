import OMAStatements.S_mo_335119
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.SimpleModule.Basic

namespace Mathoverflow335119

section

open CategoryTheory

/-- A quiver on `V` is weakly connected if `V` is nonempty and any two vertices are joined by a
finite undirected sequence of arrows. -/
def IsWeaklyConnectedQuiver (V : Type) [Quiver.{1} V] : Prop :=
  Nonempty V ∧
    ∀ u v : V, Relation.ReflTransGen (fun a b : V => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a)) u v

/-- Evaluation of a directed path in a quiver inside a ring `A`, given vertex elements `e` and
arrow elements `arr`. -/
def evalQuiverPath {V A : Type} [Quiver.{1} V] [Ring A] (e : V → A)
    (arr : ∀ {u v : V}, (u ⟶ v) → A) {u v : V} (p : Quiver.Path u v) : A :=
  Quiver.Path.rec (motive := fun _ _ => A) (e u) (fun _ a acc => acc * arr a) p

/-- An algebra `A` over a field `k` is an admissible bound-quiver algebra on a finite quiver `V`
(that is, `A` is isomorphic as a `k`-algebra to `kV / I` for a two-sided ideal `I` with
`R_V^m <= I <= R_V^2` for some `m >= 2`) if `A` carries complete pairwise orthogonal vertex
idempotents `e` and compatible arrow generators `arr` whose path evaluations span `A`, vanish in
length at least `m`, and leave vertices and arrows linearly independent modulo paths of length at
least `2`. -/
def IsAdmissibleQuiverAlgebra (k V A : Type) [Field k] [Fintype V] [Quiver.{1} V]
    [∀ u v : V, Fintype (u ⟶ v)] [Ring A] [Algebra k A] : Prop :=
  ∃ (e : V → A) (arr : ∀ {u v : V}, (u ⟶ v) → A),
    (∀ v : V, e v * e v = e v) ∧
    (∀ u v : V, u ≠ v → e u * e v = 0) ∧
    (∑ v : V, e v = 1) ∧
    (∀ {u v : V} (a : u ⟶ v), e u * arr a = arr a ∧ arr a * e v = arr a) ∧
    Submodule.span k {x : A | ∃ (u v : V) (p : Quiver.Path u v), evalQuiverPath e arr p = x} = ⊤ ∧
    (∃ m : ℕ, 2 ≤ m ∧ ∀ {u v : V} (p : Quiver.Path u v), m ≤ p.length →
      evalQuiverPath e arr p = 0) ∧
    ∀ (c₀ : V → k) (c₁ : (Σ u v : V, u ⟶ v) → k),
      (∑ v : V, c₀ v • e v) + (∑ a : (Σ u v : V, u ⟶ v), c₁ a • arr a.2.2) ∈
        Submodule.span k
          {x : A | ∃ (u v : V) (p : Quiver.Path u v), 2 ≤ p.length ∧ evalQuiverPath e arr p = x} →
      (∀ v : V, c₀ v = 0) ∧ ∀ a : (Σ u v : V, u ⟶ v), c₁ a = 0

/-- The full subcategory `mod-A` of right `A`-modules (objects of `ModuleCat A^mop`) that are
finite-dimensional over `k`. -/
abbrev FDMod (k A : Type) [Field k] [Ring A] [Algebra k A] : Type 1 :=
  ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{0} Aᵐᵒᵖ => @Module.Finite k M _ _ (Module.compHom M (algebraMap k Aᵐᵒᵖ)))

/-- The `k`-vector space dimension `dim_k M` of a right `A`-module `M`. -/
noncomputable def kFinrank (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A]
    (M : ModuleCat.{0} Aᵐᵒᵖ) : ℕ :=
  @Module.finrank k M _ _ (Module.compHom M (algebraMap k Aᵐᵒᵖ))

/-- An object `S` is a direct summand of `Y` if there is a split monomorphism `S -> Y`. -/
def IsDirectSummand {C : Type*} [Category C] (S Y : C) : Prop :=
  ∃ (i : S ⟶ Y) (r : Y ⟶ S), i ≫ r = 𝟙 S

/-- An object `X` is indecomposable if it is nonzero and admits no decomposition as a binary
biproduct of two nonzero objects. -/
def IsIndecomposable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [Limits.HasBinaryBiproducts C] (X : C) : Prop :=
  ¬ Limits.IsZero X ∧
    ∀ U V : C, Nonempty (X ≅ U ⊞ V) → Limits.IsZero U ∨ Limits.IsZero V

/-- A finite-dimensional `k`-algebra `A` is representation-finite if `mod-A` has only finitely many
isomorphism classes of indecomposable objects. -/
def IsRepresentationFinite (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (n : ℕ) (G : Fin n → FDMod k A),
    (∀ i : Fin n, IsIndecomposable (G i).obj) ∧
    (∀ i j : Fin n, Nonempty (G i ≅ G j) → i = j) ∧
    ∀ M : FDMod k A, IsIndecomposable M.obj → ∃ i : Fin n, Nonempty (M ≅ G i)

/-- A finite-dimensional `k`-algebra `A` has exact indecomposable count `n` if `mod-A` has
precisely `n` pairwise non-isomorphic indecomposable objects. -/
def HasExactIndecomposableCount (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) : Prop :=
  ∃ G : Fin n → FDMod k A,
    (∀ i : Fin n, IsIndecomposable (G i).obj) ∧
    (∀ i j : Fin n, Nonempty (G i ≅ G j) → i = j) ∧
    ∀ M : FDMod k A, IsIndecomposable M.obj → ∃ i : Fin n, Nonempty (M ≅ G i)

/-- A pair of morphisms `iota : K -> P` and `pi : P -> X` of right `A`-modules forms a projective
cover short exact sequence `0 -> Omega^1(X) -> P -> X -> 0` if `P` is projective, `0 -> K -> P -> X
-> 0` is short exact, and `pi` is right minimal in the superfluous-kernel sense that any morphism
`u : Q -> P` with `u >> pi` epimorphic is itself epimorphic. -/
def IsProjectiveCoverSeq {A : Type} [Ring A] {K P X : ModuleCat.{0} Aᵐᵒᵖ}
    (ι : K ⟶ P) (π : P ⟶ X) : Prop :=
  Projective P ∧
    ∃ h : ι ≫ π = 0, (ShortComplex.mk ι π h).ShortExact ∧
      ∀ (Q : ModuleCat.{0} Aᵐᵒᵖ) (u : Q ⟶ P), Epi (u ≫ π) → Epi u

/-- A pair of morphisms `j : M -> E` and `q : E -> C` of right `A`-modules forms an injective
envelope (minimal cosyzygy) short exact sequence `0 -> M -> E(M) -> Omega^{-1}(M) -> 0` if `E` is
injective, `0 -> M -> E -> C -> 0` is short exact, and `j` is left minimal in the essential sense
that any morphism `v : E -> T` with `j >> v` monomorphic is itself monomorphic. -/
def IsInjectiveHullSeq {A : Type} [Ring A] {M E C : ModuleCat.{0} Aᵐᵒᵖ}
    (j : M ⟶ E) (q : E ⟶ C) : Prop :=
  Injective E ∧
    ∃ h : j ≫ q = 0, (ShortComplex.mk j q h).ShortExact ∧
      ∀ (T : ModuleCat.{0} Aᵐᵒᵖ) (v : E ⟶ T), Mono (j ≫ v) → Mono v

/-- An object `X` of an abelian category has injective dimension at most `d` if it admits an exact
injective coresolution `0 -> X -> E_0 -> E_1 -> ... -> E_d -> 0` vanishing in degrees above `d`. -/
def HasInjectiveDimLE {C : Type*} [Category C] [Abelian C] (X : C) (d : ℕ) : Prop :=
  ∃ (E : ℕ → C) (ε : X ⟶ E 0) (δ : ∀ n : ℕ, E n ⟶ E (n + 1))
      (h₀ : ε ≫ δ 0 = 0) (hδ : ∀ n : ℕ, δ n ≫ δ (n + 1) = 0),
    (∀ n : ℕ, Injective (E n)) ∧
    (∀ n : ℕ, d < n → Limits.IsZero (E n)) ∧
    Mono ε ∧
    (ShortComplex.mk ε (δ 0) h₀).Exact ∧
    ∀ n : ℕ, (ShortComplex.mk (δ n) (δ (n + 1)) (hδ n)).Exact

/-- An object `X` of an abelian category has projective dimension at most `d` if it admits an exact
projective resolution `0 -> P_d -> ... -> P_1 -> P_0 -> X -> 0` vanishing in degrees above `d`. -/
def HasProjectiveDimLE {C : Type*} [Category C] [Abelian C] (X : C) (d : ℕ) : Prop :=
  ∃ (P : ℕ → C) (ε : P 0 ⟶ X) (δ : ∀ n : ℕ, P (n + 1) ⟶ P n)
      (h₀ : δ 0 ≫ ε = 0) (hδ : ∀ n : ℕ, δ (n + 1) ≫ δ n = 0),
    (∀ n : ℕ, Projective (P n)) ∧
    (∀ n : ℕ, d < n → Limits.IsZero (P n)) ∧
    Epi ε ∧
    (ShortComplex.mk (δ 0) ε h₀).Exact ∧
    ∀ n : ℕ, (ShortComplex.mk (δ (n + 1)) (δ n) (hδ n)).Exact

/-- A ring `A` has right big finitistic dimension zero (`Findim(A) = 0`) if every right `A`-module
of finite projective dimension is projective. -/
def HasZeroRightBigFinDim (A : Type) [Ring A] : Prop :=
  ∀ M : ModuleCat.{0} Aᵐᵒᵖ, (∃ d : ℕ, HasProjectiveDimLE M d) → Projective M

/-- A finite-dimensional `k`-algebra `A` has right little finitistic dimension zero (`findim(A) =
0`) if every finite-dimensional right `A`-module of finite projective dimension is projective. -/
def HasZeroRightLittleFinDim (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ M : FDMod k A, (∃ d : ℕ, HasProjectiveDimLE M.obj d) → Projective M.obj

/-- A morphism of right `A`-modules factors through a projective object. -/
def FactorsThroughProjective {A : Type} [Ring A] {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N) : Prop :=
  ∃ Q : ModuleCat.{0} Aᵐᵒᵖ, Projective Q ∧ ∃ (a : M ⟶ Q) (b : Q ⟶ N), a ≫ b = f

/-- A morphism of right `A`-modules factors through an injective object (that is, vanishes in the
injectively stable category `omod-A`). -/
def FactorsThroughInjective {A : Type} [Ring A] {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N) : Prop :=
  ∃ E : ModuleCat.{0} Aᵐᵒᵖ, Injective E ∧ ∃ (a : M ⟶ E) (b : E ⟶ N), a ≫ b = f

/-- A morphism `f : M -> N` becomes an isomorphism in the injectively stable category `omod-A`. -/
def IsInjectivelyStableIso {A : Type} [Ring A] {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N) : Prop :=
  ∃ g : N ⟶ M, FactorsThroughInjective (f ≫ g - 𝟙 M) ∧ FactorsThroughInjective (g ≫ f - 𝟙 N)

/-- A morphism `f : M -> N` is von Neumann regular in the injectively stable category `omod-A`:
there exists `s : N -> M` such that `f >> s >> f - f` factors through an injective module. -/
def IsInjectivelyStableVNR {A : Type} [Ring A] {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N) : Prop :=
  ∃ s : N ⟶ M, FactorsThroughInjective (f ≫ s ≫ f - f)

/-- A morphism `f : M -> N` lies in the Kelly-Jacobson radical `rad_{omod-A}(M, N)` of the
injectively stable category if it splits off no isomorphism on any indecomposable non-injective
right `A`-module `U`. -/
def IsInjectivelyStableRadical {k A : Type} [Field k] [Ring A] [Algebra k A]
    {M N : FDMod k A} (f : M ⟶ N) : Prop :=
  ∀ (U : FDMod k A), IsIndecomposable U.obj → ¬ Injective U.obj →
    ∀ (a : U ⟶ M) (b : N ⟶ U), ¬ IsInjectivelyStableIso (a.hom ≫ f.hom ≫ b.hom)

/-- A contravariant functor `F : (mod-A)^op -> Ab` is coherent if it is additive and finitely
presented, that is, fits into an exact sequence `Hom_A(-, Y_1) -> Hom_A(-, Y_0) -> F -> 0` for
some morphism `u : Y_1 -> Y_0` in `mod-A`. -/
def IsCoherentFunctor {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : (FDMod k A)ᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  F.Additive ∧
    ∃ (Y₁ Y₀ : FDMod k A) (u : Y₁ ⟶ Y₀) (q : preadditiveYoneda.obj Y₀ ⟶ F)
        (h : preadditiveYoneda.map u ≫ q = 0),
      Epi q ∧ (ShortComplex.mk (preadditiveYoneda.map u) q h).Exact

/-- The object property cutting out `T(A)`: coherent contravariant functors from `mod-A` to `Ab`
that vanish on all projective objects. -/
def IsStableCoherent (k A : Type) [Field k] [Ring A] [Algebra k A] :
    ObjectProperty ((FDMod k A)ᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  fun F => IsCoherentFunctor F ∧
    ∀ P : FDMod k A, Projective P.obj → Limits.IsZero (F.obj (Opposite.op P))

/-- The full subcategory `T(A)` of coherent contravariant functors `(mod-A)^op -> Ab` vanishing on
projective objects. -/
abbrev StableCoherentFunctor (k A : Type) [Field k] [Ring A] [Algebra k A] :=
  ObjectProperty.FullSubcategory (IsStableCoherent k A)

/-- An object `F` of `T(A)` represents the projectively stable Hom-functor `uHom_A(-, X)` if it is
the natural quotient of `Hom_A(-, X)` by morphisms factoring through projective right `A`-modules.
-/
def IsStableHomFunctor {k A : Type} [Field k] [Ring A] [Algebra k A]
    (X : FDMod k A) (F : StableCoherentFunctor k A) : Prop :=
  ∃ q : preadditiveYoneda.obj X ⟶ F.obj,
    (∀ M : FDMod k A, Function.Surjective (q.app (Opposite.op M))) ∧
    ∀ (M : FDMod k A) (g : M ⟶ X),
      q.app (Opposite.op M) g = 0 ↔
        ∃ Q : ModuleCat.{0} Aᵐᵒᵖ, Projective Q ∧
          ∃ (a : M.obj ⟶ Q) (b : Q ⟶ X.obj), a ≫ b = g.hom

/-- An object `E` of `T(A)` represents `Ext^1_A(-, Z)` if it arises as the connecting cokernel of
`Hom_A(-, I) -> Hom_A(-, C)` for a short exact sequence `0 -> Z -> I -> C -> 0` in `mod-A` with `I`
injective. -/
def IsExt1Functor {k A : Type} [Field k] [Ring A] [Algebra k A]
    (Z : FDMod k A) (E : StableCoherentFunctor k A) : Prop :=
  ∃ (I C : FDMod k A) (j : Z ⟶ I) (p : I ⟶ C) (hjp : j.hom ≫ p.hom = 0)
      (δ : preadditiveYoneda.obj C ⟶ E.obj) (hδ : preadditiveYoneda.map p ≫ δ = 0),
    Injective I.obj ∧
    (ShortComplex.mk j.hom p.hom hjp).ShortExact ∧
    Epi δ ∧
    (ShortComplex.mk (preadditiveYoneda.map p) δ hδ).Exact

/-- A morphism `eta : E_1 -> E_2` in `T(A)` represents the induced morphism `Ext^1_A(-, f) :
Ext^1_A(-, Z_1) -> Ext^1_A(-, Z_2)` of a morphism `f : Z_1 -> Z_2` in `mod-A` via a morphism of
injective-middle short exact sequences. -/
def IsExt1Map {k A : Type} [Field k] [Ring A] [Algebra k A]
    {Z₁ Z₂ : FDMod k A} {E₁ E₂ : StableCoherentFunctor k A}
    (f : Z₁ ⟶ Z₂) (η : E₁ ⟶ E₂) : Prop :=
  ∃ (I₁ C₁ I₂ C₂ : FDMod k A) (j₁ : Z₁ ⟶ I₁) (p₁ : I₁ ⟶ C₁) (h₁ : j₁.hom ≫ p₁.hom = 0)
      (j₂ : Z₂ ⟶ I₂) (p₂ : I₂ ⟶ C₂) (h₂ : j₂.hom ≫ p₂.hom = 0)
      (g : I₁ ⟶ I₂) (c : C₁ ⟶ C₂)
      (δ₁ : preadditiveYoneda.obj C₁ ⟶ E₁.obj) (hδ₁ : preadditiveYoneda.map p₁ ≫ δ₁ = 0)
      (δ₂ : preadditiveYoneda.obj C₂ ⟶ E₂.obj) (hδ₂ : preadditiveYoneda.map p₂ ≫ δ₂ = 0),
    Injective I₁.obj ∧ Injective I₂.obj ∧
    (ShortComplex.mk j₁.hom p₁.hom h₁).ShortExact ∧
    (ShortComplex.mk j₂.hom p₂.hom h₂).ShortExact ∧
    j₁ ≫ g = f ≫ j₂ ∧ p₁ ≫ c = g ≫ p₂ ∧
    Epi δ₁ ∧ (ShortComplex.mk (preadditiveYoneda.map p₁) δ₁ hδ₁).Exact ∧
    Epi δ₂ ∧ (ShortComplex.mk (preadditiveYoneda.map p₂) δ₂ hδ₂).Exact ∧
    δ₁ ≫ η.hom = preadditiveYoneda.map c ≫ δ₂

/-- An object `F` of `T(A)` has injective dimension at most `d` in `T(A)` if there is an exact
coresolution `0 -> F -> E_0 -> E_1 -> ... -> E_d -> 0` in `T(A)` whose terms `E_n` are injective
objects of `T(A)` and vanish in degrees strictly above `d`. -/
def HasStableFunctorInjDimLE {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : StableCoherentFunctor k A) (d : ℕ) : Prop :=
  ∃ (E : ℕ → StableCoherentFunctor k A) (ε : F ⟶ E 0) (δ : ∀ n : ℕ, E n ⟶ E (n + 1))
      (h₀ : ε.hom ≫ (δ 0).hom = 0) (hδ : ∀ n : ℕ, (δ n).hom ≫ (δ (n + 1)).hom = 0),
    (∀ n : ℕ, Injective (E n)) ∧
    (∀ n : ℕ, d < n → Limits.IsZero (E n)) ∧
    Mono ε.hom ∧
    (ShortComplex.mk ε.hom (δ 0).hom h₀).Exact ∧
    ∀ n : ℕ, (ShortComplex.mk (δ n).hom (δ (n + 1)).hom (hδ n)).Exact

/-- An object `F` of `T(A)` has exact injective dimension `d` in `T(A)`. -/
def HasExactStableFunctorInjDim {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : StableCoherentFunctor k A) (d : ℕ) : Prop :=
  HasStableFunctorInjDimLE F d ∧ ∀ d' : ℕ, d' < d → ¬ HasStableFunctorInjDimLE F d'

/-- A sequence `(Z, d)` in `mod-A` is a minimal Auslander-Reiten cosyzygy orbit of a short exact
sequence `0 -> K -> P -> X -> 0` if `(Z 0, Z 1, Z 2) = (K, P, X)`, `(d 0, d 1) = (iota, pi)`, each
`Z (n + 3) = Omega^{-1}(Z n)` is formed by a minimal injective hull sequence `0 -> Z n -> E n ->
Z (n + 3) -> 0`, `d 2 : X -> Z 3` is induced by extending `j 0 : K -> E 0` along `iota`, and each
`d (n + 3)` is the induced cosyzygy morphism `Omega^{-1}(d n)`. -/
def IsMinimalCosyzygyOrbit {k A : Type} [Field k] [Ring A] [Algebra k A]
    {K P X : FDMod k A} (ι : K ⟶ P) (π : P ⟶ X)
    (Z : ℕ → FDMod k A) (d : ∀ n : ℕ, Z n ⟶ Z (n + 1)) : Prop :=
  ∃ (E : ℕ → FDMod k A) (j : ∀ n : ℕ, Z n ⟶ E n) (q : ∀ n : ℕ, E n ⟶ Z (n + 3))
      (e₀ : Z 0 ≅ K) (e₁ : Z 1 ≅ P) (e₂ : Z 2 ≅ X) (g₀ : P ⟶ E 0)
      (g : ∀ n : ℕ, E n ⟶ E (n + 1)),
    (∀ n : ℕ, IsInjectiveHullSeq (j n).hom (q n).hom) ∧
    d 0 ≫ e₁.hom = e₀.hom ≫ ι ∧
    d 1 ≫ e₂.hom = e₁.hom ≫ π ∧
    ι ≫ g₀ = e₀.inv ≫ j 0 ∧
    π ≫ e₂.inv ≫ d 2 = g₀ ≫ q 0 ∧
    ∀ n : ℕ, j n ≫ g n = d n ≫ j (n + 1) ∧ q n ≫ d (n + 3) = g n ≫ q (n + 1)

/-- A coresolution `0 -> F -> I 0 -> I 1 -> ...` in `T(A)` is an Auslander-Reiten injective
coresolution associated with a cosyzygy orbit `(Z, d)` if it is exact in `T(A)`, every `I n` is an
injective object of `T(A)` representing `Ext^1_A(-, Z n)`, and every differential `delta n`
represents `Ext^1_A(-, d n)`. -/
def IsARCoresolution {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : StableCoherentFunctor k A) (I : ℕ → StableCoherentFunctor k A)
    (ε : F ⟶ I 0) (δ : ∀ n : ℕ, I n ⟶ I (n + 1))
    (Z : ℕ → FDMod k A) (d : ∀ n : ℕ, Z n ⟶ Z (n + 1)) : Prop :=
  ∃ (h₀ : ε.hom ≫ (δ 0).hom = 0) (hδ : ∀ n : ℕ, (δ n).hom ≫ (δ (n + 1)).hom = 0),
    (∀ n : ℕ, Injective (I n)) ∧
    (∀ n : ℕ, IsExt1Functor (Z n) (I n)) ∧
    (∀ n : ℕ, IsExt1Map (d n) (δ n)) ∧
    Mono ε.hom ∧
    (ShortComplex.mk ε.hom (δ 0).hom h₀).Exact ∧
    ∀ n : ℕ, (ShortComplex.mk (δ n).hom (δ (n + 1)).hom (hδ n)).Exact

/-- An exact injective coresolution `0 -> F -> I 0 -> I 1 -> ...` in `T(A)` is globally minimal if
`epsilon : F -> I 0` is essential and for every `n >= 0`, the kernel subobject `ker(delta (n + 1))`
is essential in `I (n + 1)`. -/
def IsMinimalInjectiveCoresolution {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : StableCoherentFunctor k A) (I : ℕ → StableCoherentFunctor k A)
    (ε : F ⟶ I 0) (δ : ∀ n : ℕ, I n ⟶ I (n + 1)) : Prop :=
  ∃ (h₀ : ε.hom ≫ (δ 0).hom = 0) (hδ : ∀ n : ℕ, (δ n).hom ≫ (δ (n + 1)).hom = 0),
    (∀ n : ℕ, Injective (I n)) ∧
    Mono ε.hom ∧
    (ShortComplex.mk ε.hom (δ 0).hom h₀).Exact ∧
    (∀ n : ℕ, (ShortComplex.mk (δ n).hom (δ (n + 1)).hom (hδ n)).Exact) ∧
    (∀ (T : StableCoherentFunctor k A) (v : I 0 ⟶ T), Mono (ε ≫ v) → Mono v) ∧
    ∀ (n : ℕ) (T : StableCoherentFunctor k A) (v : I (n + 1) ⟶ T),
      (∀ (W : StableCoherentFunctor k A) (w : W ⟶ I (n + 1)),
        w ≫ δ (n + 1) = 0 → w ≫ v = 0 → w = 0) →
      Mono v

/-- An injective coresolution `0 -> F -> I 0 -> I 1 -> ...` in `T(A)` is minimal strictly before its
first zero term if essentiality holds at every degree `n` for which `I 0, ..., I n` are all nonzero.
-/
def IsMinimalBeforeFirstZero {k A : Type} [Field k] [Ring A] [Algebra k A]
    (F : StableCoherentFunctor k A) (I : ℕ → StableCoherentFunctor k A)
    (ε : F ⟶ I 0) (δ : ∀ n : ℕ, I n ⟶ I (n + 1)) : Prop :=
  (¬ Limits.IsZero (I 0) →
    ∀ (T : StableCoherentFunctor k A) (v : I 0 ⟶ T), Mono (ε ≫ v) → Mono v) ∧
  ∀ n : ℕ, (∀ m : ℕ, m ≤ n + 1 → ¬ Limits.IsZero (I m)) →
    ∀ (T : StableCoherentFunctor k A) (v : I (n + 1) ⟶ T),
      (∀ (W : StableCoherentFunctor k A) (w : W ⟶ I (n + 1)),
        w ≫ δ (n + 1) = 0 → w ≫ v = 0 → w = 0) →
      Mono v

/-- Iterated binary biproduct of `m` copies of an object `U`. -/
noncomputable def iterBiprod {C : Type*} [Category C] [Limits.HasZeroObject C]
    [Limits.HasZeroMorphisms C] [Limits.HasBinaryBiproducts C] (U : C) (m : ℕ) : C :=
  Nat.rec (⊥_ C) (fun _ acc => U ⊞ acc) m

/-- An object `Z` has Krull-Schmidt multiplicity `m` of an indecomposable object `U` if `Z`
decomposes as the direct sum of `m` copies of `U` and a complement containing no direct summand
isomorphic to `U`. -/
def HasKSMultiplicity {C : Type*} [Category C] [Limits.HasZeroObject C]
    [Limits.HasZeroMorphisms C] [Limits.HasBinaryBiproducts C] (U Z : C) (m : ℕ) : Prop :=
  ∃ R : C, ¬ IsDirectSummand U R ∧ Nonempty (Z ≅ iterBiprod U m ⊞ R)

/-- A morphism `f : M -> N` in `mod-A` has exact `U`-isotypic radical-quotient rank `r` in the
injectively stable category `omod-A` (equal to `rank_{D_U}(top_U(f))` over the residual division
ring `D_U = oEnd_A(U) / rad oEnd_A(U)`) if `f` induces an injectively stable isomorphism on an
`r`-fold biproduct of `U` and on no `(r + 1)`-fold biproduct of `U`. -/
def HasStableIsotypicRank {k A : Type} [Field k] [Ring A] [Algebra k A]
    (U : FDMod k A) {M N : FDMod k A} (f : M ⟶ N) (r : ℕ) : Prop :=
  (∃ (a : iterBiprod U.obj r ⟶ M.obj) (b : N.obj ⟶ iterBiprod U.obj r),
    IsInjectivelyStableIso (a ≫ f.hom ≫ b)) ∧
  ¬ ∃ (a : iterBiprod U.obj (r + 1) ⟶ M.obj) (b : N.obj ⟶ iterBiprod U.obj (r + 1)),
    IsInjectivelyStableIso (a ≫ f.hom ≫ b)

/-- A right `R`-module is uniserial if its lattice of submodules is totally ordered by inclusion. -/
def IsUniserialModule {R : Type} [Ring R] (M : ModuleCat.{0} R) : Prop :=
  ∀ N₁ N₂ : Submodule R M, N₁ ≤ N₂ ∨ N₂ ≤ N₁

/-- A finite-dimensional `k`-algebra `A` is a Nakayama (artinian serial) algebra if every
indecomposable projective object and every indecomposable injective object of `mod-A` is uniserial.
-/
def IsNakayamaAlgebra (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  (∀ P : FDMod k A, IsIndecomposable P.obj → Projective P.obj → IsUniserialModule P.obj) ∧
  (∀ E : FDMod k A, IsIndecomposable E.obj → Injective E.obj → IsUniserialModule E.obj)

/-- A ring `A` is radical-square-zero if the product of any two elements of its Jacobson radical
vanishes. -/
def IsRadicalSquareZero (A : Type) [Ring A] : Prop :=
  ∀ x y : A, x ∈ Ring.jacobson A → y ∈ Ring.jacobson A → x * y = 0

/-- The stable functor category `T(A)` has exact right self-injective dimension `g` if every
projectively stable Hom-functor `uHom_A(-, X)` (`X` in `mod-A`) has injective dimension at most `g`
in `T(A)` and some `uHom_A(-, X)` has exact injective dimension `g`. When `A` is
representation-finite and both `T(A)` and `T(A^op)` have exact right self-injective dimension `g`,
the stable Auslander algebra `sAus(A)` is two-sided Iwanaga-Gorenstein of exact Gorenstein and
finitistic Gorenstein dimension `g`. -/
def HasStableAuslanderRightInjDim (k A : Type) [Field k] [Ring A] [Algebra k A] (g : ℕ) : Prop :=
  (∀ (X : FDMod k A) (F : StableCoherentFunctor k A),
    IsStableHomFunctor X F → HasStableFunctorInjDimLE F g) ∧
  ∃ (X : FDMod k A) (F : StableCoherentFunctor k A),
    IsStableHomFunctor X F ∧ HasExactStableFunctorInjDim F g

/-- The finite-dimensional `k`-algebra dimension `dim_k uEnd_A(G)` of the basic stable Auslander
algebra of a representation-finite `k`-algebra `A`, expressed as the sum of `k`-dimensions of all
projectively stable Hom-spaces between representatives of the non-projective indecomposables. -/
def HasBasicStableAuslanderDim (k A : Type) [Field k] [Ring A] [Algebra k A] (D : ℕ) : Prop :=
  ∃ (n : ℕ) (G : Fin n → FDMod k A) (F : Fin n → StableCoherentFunctor k A),
    (∀ i : Fin n, IsIndecomposable (G i).obj) ∧
    (∀ i j : Fin n, Nonempty (G i ≅ G j) → i = j) ∧
    (∀ M : FDMod k A, IsIndecomposable M.obj → ∃ i : Fin n, Nonempty (M ≅ G i)) ∧
    (∀ i : Fin n, IsStableHomFunctor (G i) (F i)) ∧
    ∃ d : Fin n → Fin n → ℕ,
      (∀ i j : Fin n,
        ∃ φ : ((F j).obj.obj (Opposite.op (G i)) : Type) ≃+ (Fin (d i j) → k),
          ∀ (c : k) (x : ((F j).obj.obj (Opposite.op (G i)) : Type)),
            ∀ sc : (G i) ⟶ (G i),
              (∀ y : (G i).obj, sc.hom.hom y = (algebraMap k Aᵐᵒᵖ c) • y) →
              φ ((F j).obj.map (Opposite.op sc) x) = c • φ x) ∧
      (∑ i : Fin n, ∑ j : Fin n, d i j) = D

/-- A quadruple `(A, X, P, K)` is a Question 4 counterexample datum over `k` if `X` is an
indecomposable non-projective object of `mod-A` of codominant dimension zero with projective cover
`0 -> K -> P -> X -> 0`, every indecomposable direct summand of `X`, `P`, and `K` has infinite
injective dimension in `Mod-A`, and yet `uHom_A(-, X)` has exact finite injective dimension `d` in
`T(A)`. -/
def IsQuestion4Counterexample (k A : Type) [Field k] [Ring A] [Algebra k A]
    (X P K : FDMod k A) (d : ℕ) : Prop :=
  ∃ (ι : K ⟶ P) (π : P ⟶ X) (F : StableCoherentFunctor k A),
    IsIndecomposable X.obj ∧
    ¬ Projective X.obj ∧
    IsProjectiveCoverSeq ι.hom π.hom ∧
    ¬ Injective P.obj ∧
    (∀ S : ModuleCat.{0} Aᵐᵒᵖ, IsIndecomposable S →
      (IsDirectSummand S X.obj ∨ IsDirectSummand S P.obj ∨ IsDirectSummand S K.obj) →
      ¬ ∃ n : ℕ, HasInjectiveDimLE S n) ∧
    IsStableHomFunctor X F ∧
    HasExactStableFunctorInjDim F d

/-- A triple `(X, P, K)` is a three-indecomposable Question 4 counterexample datum of exact
injective dimension `d` if `IsQuestion4Counterexample k A X P K d` holds and both `P` and `K` are
also indecomposable. -/
def IsThreeIndecQ4Counterexample (k A : Type) [Field k] [Ring A] [Algebra k A]
    (X P K : FDMod k A) (d : ℕ) : Prop :=
  IsQuestion4Counterexample k A X P K d ∧ IsIndecomposable P.obj ∧ IsIndecomposable K.obj

end

section
open CategoryTheory Category Limits ShortComplex Opposite ModuleCat Finset
open Function (Surjective LeftInverse RightInverse)
open Preadditive (add_comp comp_add sub_comp comp_sub neg_comp comp_neg sum_comp)
open Injective (factorThru comp_factorThru)
open Abelian (epiDesc comp_epiDesc monoLift monoLift_comp)
open MulOpposite (op_mul op_neg op_unop unop_injective)
open Limits.biprod (lift desc fst snd inl inr lift_fst lift_snd inl_fst inr_snd inl_snd inr_fst
 inl_desc inr_desc inl_desc_assoc inr_desc_assoc lift_desc map_fst map_snd total hom_ext')
open Limits.cokernel (π π_desc)
open Limits.kernel (ι lift_ι)
open AddMonoidHom (mk')
open Quotient (inductionOn' inductionOn₂' liftOn' out_eq')
open Pi (single single_apply single_eq_same single_eq_of_ne' smul_apply basisFun)
open FiniteDimensional (of_injective)
open Module.Finite (of_surjective)
open IsZero (iff_id_eq_zero)
open Algebra (smul_def commutes)
open LinearMap (ker range ker_eq_bot eventually_isCompl_ker_pow_range_pow)
open Submodule (eq_bot_iff mem_sup projectionOnto projectionOnto_apply_left prodEquivOfIsCompl)
open Module (Dual finBasis finrank finrank_zero_iff finrank_prod evalEquiv)
open Filter (eventually_atTop)
open Nat (le_succ find_spec find_min')
private abbrev p1_m {C : Type*} [Category C] {P : ObjectProperty C} {X Y : P.FullSubcategory}
 (f : X.obj ⟶ Y.obj) : X ⟶ Y := ⟨f⟩
noncomputable section
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
private abbrev p1_u := @InducedCategory.Hom.ext
private abbrev p1_g := @congrArg
private abbrev p1_s := @ModuleCat.epi_iff_surjective
private abbrev p1_i := @ModuleCat.mono_iff_injective
private abbrev p1_e := @LinearMap.ext
private abbrev p1_x := @moduleCat_exact_iff
private abbrev p1_r := @MulOpposite.op
private abbrev p1_O := @cokernel.condition
private abbrev p1_R := @kernel.condition
private abbrev p1_H := @Projective.factorThru
private abbrev p1_K := @Projective.factorThru_comp
private abbrev p1_a := @AddCommGrpCat.ofHom
private abbrev p1_p := @FactorsThroughProjective
private abbrev p1_J := @FactorsThroughInjective
private abbrev p1_d := @IsIndecomposable
private abbrev p1_2 := @sum_add_distrib
private abbrev p1_4 := @sum_congr
private abbrev p1_0 := @map_zero
private abbrev p1_3 := @map_add
private abbrev p1_6 := @cancel_mono
private abbrev p1_7 := @cancel_epi
private abbrev p1_8 := @sub_eq_zero
private abbrev p1_9 := @ModuleCat.comp_apply
private abbrev p1_F {R : Type} [Ring R] {M N : ModuleCat.{0} R} : (M ⊞ N : ModuleCat.{0} R) ⟶ M := fst
private abbrev p1_G {R : Type} [Ring R] {M N : ModuleCat.{0} R} : (M ⊞ N : ModuleCat.{0} R) ⟶ N := snd
private abbrev p1_N {R : Type} [Ring R] {M N : ModuleCat.{0} R} : M ⟶ (M ⊞ N : ModuleCat.{0} R) := inl
private abbrev p1_T {R : Type} [Ring R] {M N : ModuleCat.{0} R} : N ⟶ (M ⊞ N : ModuleCat.{0} R) := inr
private abbrev p1_L (k : Type) {X Y : Type} [Field k] [AddCommGroup X] [AddCommGroup Y]
 (i : Module k X) (j : Module k Y) := @LinearMap k k _ _ (RingHom.id k) X Y _ _ i j
private lemma p1_o {C : Type*} [Category C] {P : ObjectProperty C} {X Y Z : P.FullSubcategory}
 (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
private lemma p1_n {C : Type*} [Category C] [Preadditive C] {P : ObjectProperty C}
 {X Y : P.FullSubcategory} (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
private lemma p1_h {C : Type*} [Category C] {P : ObjectProperty C} {X Y : P.FullSubcategory}
 {f g : X ⟶ Y} (h : f = g) : f.hom = g.hom := p1_g InducedCategory.Hom.hom h
private lemma p1_c {C : Type*} [Category C] {F : C → C → Type*} {T : C → Type*}
 [∀ X Y, FunLike (F X Y) (T X) (T Y)] [ConcreteCategory C F] {X Y : C} {f g : X ⟶ Y}
 (h : f = g) (x : ToType X) : f x = g x := ConcreteCategory.congr_hom h x
private abbrev p1_y {C : Type*} [Category C] [Preadditive C] : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat :=
 preadditiveYoneda
private abbrev p1_M (k A : Type) [Field k] [Ring A] [Algebra k A] := FDMod k A
private abbrev p1_C (k A : Type) [Field k] [Ring A] [Algebra k A] := (FDMod k A)ᵒᵖ ⥤ AddCommGrpCat.{0}
private abbrev p1_S (k A : Type) [Field k] [Ring A] [Algebra k A] := StableCoherentFunctor k A
private lemma p1_se {C : Type*} [Category C] [HasZeroMorphisms C] {S : ShortComplex C} (a : S.Exact)
 (b : Mono S.f) (c : Epi S.g) : S.ShortExact := { exact := a, mono_f := b, epi_g := c }
private lemma p1_lk {R : Type} [Ring R] {M N : ModuleCat.{0} R} (f : M ⟶ N)
 (h : ∀ x, f x = 0 → x = 0) : Mono f := (p1_i f).mpr (ker_eq_bot.mp ((eq_bot_iff _).mpr h))
private lemma p1_bj {R : Type} [Ring R] {M N : ModuleCat.{0} R} {x y : (M ⊞ N : ModuleCat.{0} R)}
 (a : p1_F x = p1_F y) (b : p1_G x = p1_G y) : x = y :=
 (biprodIsoProd M N).toLinearEquiv.injective (Prod.ext a b)
private abbrev p1_km (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A]
 (M : ModuleCat.{0} Aᵐᵒᵖ) : Module k M := Module.compHom M (algebraMap k Aᵐᵒᵖ)
private def p1_kl (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] {M N : ModuleCat.{0} Aᵐᵒᵖ}
 (f : M ⟶ N) : p1_L k (p1_km k M) (p1_km k N) :=
 letI := p1_km k M; letI := p1_km k N; ⟨⟨f.hom, p1_3 f.hom⟩, fun c => f.hom.map_smul (algebraMap k Aᵐᵒᵖ c)⟩
private lemma p1_mf {T : Type} [AddCommGroup T] [Module Aᵐᵒᵖ T] [i : Module k T] [Module.Finite k T]
 (h : ∀ (c : k) (x : T), algebraMap k Aᵐᵒᵖ c • x = c • x) : @Module.Finite k (of Aᵐᵒᵖ T) _ _ (p1_km k (of Aᵐᵒᵖ T)) :=
 @(Module.ext' (p1_km k (of Aᵐᵒᵖ T)) i h).symm.rec _ _ (fun m _ => @Module.Finite k T _ _ m) inferInstance _
private lemma p1_an (M : p1_M k A) : IsArtinian Aᵐᵒᵖ M.obj ∧ IsNoetherian Aᵐᵒᵖ M.obj :=
 let _ := p1_km k M.obj; have _ : Module.Finite k M.obj := M.2
 have _ := IsScalarTower.of_algebraMap_smul (R := k) (A := Aᵐᵒᵖ) (M := M.obj) fun _ _ => rfl
 ⟨isArtinian_of_tower k inferInstance, isNoetherian_of_tower k inferInstance⟩
private lemma p1_fm {M : ModuleCat.{0} Aᵐᵒᵖ} {N : p1_M k A} (f : M ⟶ N.obj) (h : Mono f) :
 @Module.Finite k M _ _ (p1_km k M) :=
 let _ := p1_km k M; let _ := p1_km k N.obj; have _ : Module.Finite k N.obj := N.2
 of_injective (p1_kl k f) ((p1_i f).mp h)
private def p1_f0 (k A : Type) [Field k] [Ring A] [Algebra k A] : p1_M k A :=
 ⟨of Aᵐᵒᵖ PUnit, p1_mf fun _ _ => rfl⟩
private abbrev p1_fb (M N : p1_M k A) : p1_M k A :=
 ⟨M.obj ⊞ N.obj, let _ := p1_km k M.obj; let _ := p1_km k N.obj; let _ := p1_km k (M.obj ⊞ N.obj)
  have _ : Module.Finite k M.obj := M.2; have _ : Module.Finite k N.obj := N.2
  of_injective ((p1_kl k fst).prod (p1_kl k snd)) fun _ _ h => p1_bj (p1_g Prod.fst h) (p1_g Prod.snd h)⟩
private abbrev p1_fk {M N : p1_M k A} (f : M ⟶ N) : p1_M k A := ⟨_, p1_fm (ι f.hom) inferInstance⟩
private abbrev p1_fc {M N : p1_M k A} (f : M ⟶ N) : p1_M k A :=
 ⟨cokernel f.hom, let _ := p1_km k N.obj; let _ := p1_km k (cokernel f.hom); have _ : Module.Finite k N.obj := N.2
  of_surjective (p1_kl k (π f.hom)) ((p1_s (π f.hom)).mp inferInstance)⟩
private lemma p1_kx {C : Type*} [Category C] [Abelian C] {X Y : C} (f : X ⟶ Y) :
 (mk (ι f) f (p1_R f)).Exact := exact_of_f_is_kernel _ (kernelIsKernel f)
private lemma p1_cx {C : Type*} [Category C] [Abelian C] {X Y : C} (f : X ⟶ Y) :
 (mk f (π f) (p1_O f)).Exact := exact_of_g_is_cokernel _ (cokernelIsCokernel f)
private lemma p1_ft {M : p1_M k A} (f : M.obj ⟶ M.obj) :
 ∃ m, IsCompl (ker (f.hom ^ (m + 1))) (range (f.hom ^ (m + 1))) :=
 have ⟨_, _⟩ := p1_an M; let ⟨m, h⟩ := eventually_atTop.mp (eventually_isCompl_ker_pow_range_pow f.hom)
 ⟨m, h _ (le_succ m)⟩
private lemma p1_fs {M : p1_M k A} (f : M.obj ⟶ M.obj)
 (h : ∀ (n : ℕ) (R : p1_M k A) (r : R.obj ⟶ M.obj) (q t : M.obj ⟶ R.obj),
  r ≫ q = 𝟙 R.obj → (∀ y, r (t y) = (f.hom ^ n) y) → kFinrank k M.obj ≤ kFinrank k R.obj) :
 ∃ m : ℕ, Function.Bijective (f.hom ^ (m + 1)) := by
 obtain ⟨m, c⟩ := p1_ft f; let d := f.hom ^ (m + 1); let r : of Aᵐᵒᵖ (range d) ⟶ M.obj := ofHom (range d).subtype
 let R : p1_M k A := ⟨_, p1_fm r (p1_lk r fun _ h => Subtype.ext h)⟩
 have _ := h (m + 1) R r (ofHom (projectionOnto _ _ c.symm)) (ofHom d.rangeRestrict)
  (hom_ext (p1_e (projectionOnto_apply_left c.symm))) fun _ => rfl
 let _ := p1_km k M.obj; have _ : Module.Finite k M.obj := M.2; let g := p1_kl k (ofHom d)
 have _ : kFinrank k R.obj + finrank k (ker g) = kFinrank k M.obj := g.finrank_range_add_finrank_ker
 have z := (Submodule.finrank_eq_zero (S := ker g)).mp (by omega)
 have i := ker_eq_bot.mp ((eq_bot_iff _).mpr fun x => (eq_bot_iff _).mp z x)
 exact ⟨m, i, (p1_an M).1.surjective_of_injective_endomorphism _ i⟩
private lemma p1_el {X : p1_M k A} (hX : p1_d X.obj) (f : End X.obj) : IsUnit f ∨ IsUnit (1 - f) := by
 obtain ⟨m, c⟩ := p1_ft f; let n := m + 1; let U := of Aᵐᵒᵖ (range (f.hom ^ n)); let V := of Aᵐᵒᵖ (ker (f.hom ^ n))
 rcases hX.2 U V ⟨(prodEquivOfIsCompl _ _ c.symm).symm.toModuleIso.trans (biprodIsoProd U V).symm⟩ with h | h
 · have z : f ^ n = 0 := hom_ext (p1_e fun x =>
    (Nat.rec (motive := fun t => (f ^ t).hom x = (f.hom ^ t) x) rfl
     (fun _ i => by rw [pow_succ', End.mul_def, pow_succ']; exact p1_g f.hom i) n).trans
     (p1_g Subtype.val (p1_c (h.eq_of_src (𝟙 _) 0) ⟨_, x, rfl⟩)))
   have e : (∑ i ∈ Finset.range n, f ^ i) * (1 - f) = 1 := by simpa [z, sub_eq_add_neg] using geom_sum_mul_neg f n
   exact .inr ⟨⟨1 - f, _, (Commute.sum_left _ _ _ fun i _ => ((Commute.one_right f).sub_right rfl).pow_left i).symm.eq.trans e, e⟩, rfl⟩
 · have _ := p1_lk f fun x w => p1_g Subtype.val (p1_c (h.eq_of_src (𝟙 _) 0)
    ⟨x, by rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, w, map_zero]⟩)
   have _ := (p1_s f).mpr ((p1_an X).1.surjective_of_injective_endomorphism f.hom ((p1_i f).mp inferInstance))
   have _ := isIso_of_mono_of_epi f; exact .inl ⟨⟨f, inv f, IsIso.inv_hom_id f, IsIso.hom_inv_id f⟩, rfl⟩
private lemma p1_le {X : p1_M k A} {F : p1_S k A} {P : Prop} (hX : p1_d X.obj)
 (hz : IsZero F ↔ P) (g : ¬P → ∃ f : End X →+* End F, Surjective f) : p1_d F.obj ↔ ¬P := by
 have z0 : IsZero F.obj ↔ P := (iff_id_eq_zero _).trans (((iff_id_eq_zero F).trans ⟨p1_h, p1_u⟩).symm.trans hz)
 refine ⟨fun h => mt z0.mpr h.1, fun n => ⟨mt z0.mp n, fun _ _ ⟨e⟩ => ?_⟩⟩
 obtain ⟨q, sq⟩ := g n; let w : End F.obj := e.hom ≫ fst ≫ inl ≫ e.inv; obtain ⟨r, hr⟩ := sq (p1_m w)
 let q' : End X.obj →+* End F.obj := ⟨⟨⟨fun f => (q (p1_m f)).hom, p1_h q.map_one⟩, fun _ _ => p1_h (q.map_mul _ _)⟩, p1_h q.map_zero, fun _ _ => p1_h (q.map_add _ _)⟩
 have hr' : q' r.hom = w := p1_h hr
 have m : q' r.hom * (1 - q' r.hom) = 0 := by rw [mul_sub, mul_one, hr', End.mul_def]; simp [w, assoc, e.inv_hom_id_assoc]
 have d : w = 0 ∨ w = 𝟙 F.obj := hr' ▸ (p1_el hX r.hom).symm.imp
  (fun u => let ⟨v, hv⟩ := u.map q'; by rw [map_sub, map_one] at hv; rw [← hv] at m; have e : (v⁻¹).1 ≫ v.1 = 𝟙 F.obj := v.val_inv; simpa [End.mul_def, ← assoc, e] using p1_g (· * (v⁻¹).1) m)
  fun u => let ⟨v, hv⟩ := u.map q'; by rw [← hv] at m ⊢; have e : v.1 ≫ (v⁻¹).1 = 𝟙 F.obj := v.inv_val; exact (eq_of_sub_eq_zero (by simpa [End.mul_def, assoc, e] using p1_g ((v⁻¹).1 * ·) m)).symm
 exact d.imp (fun t => (iff_id_eq_zero _).mpr (by simpa [w, assoc, e.inv_hom_id_assoc] using p1_g (inl ≫ e.inv ≫ · ≫ e.hom ≫ fst) t))
  fun t => (iff_id_eq_zero _).mpr (by simpa [w, assoc, e.inv_hom_id_assoc] using (p1_g (inr ≫ e.inv ≫ · ≫ e.hom ≫ snd) t).symm)
private lemma p1_ps {R : Type} [Ring R] {r : ℕ} (v : Fin r → R) :
 ∑ i, v i • (single i 1 : Fin r → R) = v := funext fun _ => by simp [sum_apply, single_apply]
private def p1_fr (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] (r : ℕ) : p1_M k A :=
 ⟨of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ), p1_mf fun c v => funext fun i => (smul_def c (v i)).symm⟩
private lemma p1_fp [Module.Finite k A] (r : ℕ) : Projective (p1_fr k A r).obj :=
 have _ := Module.Projective.of_basis (basisFun Aᵐᵒᵖ (Fin r))
 @projective_of_categoryTheory_projective _ _ (of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)) _
private lemma p1_fe [Module.Finite k A] (M : p1_M k A) : ∃ (r : ℕ) (f : p1_fr k A r ⟶ M), Epi f.hom :=
 let _ := p1_km k M.obj; have _ : Module.Finite k M.obj := M.2; let b := finBasis k M.obj
 ⟨_, p1_m (ofHom ⟨⟨fun v => ∑ i, v i • b i, fun _ _ => by simp [add_smul, sum_add_distrib]⟩,
  fun _ _ => by simp [mul_smul, smul_sum]⟩),
  (p1_s _).mpr fun m => ⟨fun i => algebraMap k Aᵐᵒᵖ (b.repr m i), b.sum_repr m⟩⟩
private lemma p1_pf {M P X : ModuleCat.{0} Aᵐᵒᵖ} (hP : Projective P) (p : P ⟶ X) (hp : Epi p)
 (g : M ⟶ X) : p1_p g ↔ ∃ h, h ≫ p = g :=
 ⟨fun ⟨_, _, a, b, e⟩ => ⟨a ≫ p1_H b p, by simp [e]⟩, fun ⟨h, e⟩ => ⟨P, hP, h, p, e⟩⟩
private lemma p1_pr {C : Type*} [Category C] {X P : C} (hP : Projective P) (i : X ⟶ P) (r : P ⟶ X)
 (h : i ≫ r = 𝟙 X) : Projective X :=
 ⟨fun f e _ => ⟨i ≫ p1_H (r ≫ f) e, by rw [assoc, p1_K, ← assoc, h, id_comp]⟩⟩
private lemma p1_ir {C : Type*} [Category C] {X E : C} (hE : Injective E) (i : X ⟶ E) (r : E ⟶ X)
 (h : i ≫ r = 𝟙 X) : Injective X :=
 ⟨fun g m _ => ⟨factorThru (g ≫ i) m ≫ r, by rw [← assoc, comp_factorThru, assoc, h, comp_id]⟩⟩
private lemma p1_pc [Module.Finite k A] (X : p1_M k A) :
 ∃ (K P : p1_M k A) (i : K ⟶ P) (p : P ⟶ X), IsProjectiveCoverSeq i.hom p.hom := by
 let c := fun d => ∃ (P : p1_M k A) (p : P ⟶ X), Projective P.obj ∧ Epi p.hom ∧ kFinrank k P.obj = d
 have x : ∃ d, c d := let ⟨r, p, h⟩ := p1_fe X; ⟨_, _, p, p1_fp r, h, rfl⟩
 let _ := Classical.decPred c; obtain ⟨P, p, hP, hp, d⟩ := find_spec x
 refine ⟨p1_fk p, P, p1_m (ι p.hom), p, hP, p1_R _, p1_se (p1_kx _) inferInstance hp, fun Q u hu => ?_⟩
 let j : of Aᵐᵒᵖ (range u.hom) ⟶ P.obj := ofHom (range u.hom).subtype
 have _ := @epi_of_epi _ _ _ _ _ (ofHom u.hom.rangeRestrict : Q ⟶ _) (j ≫ p.hom) hu
 let s := p1_H p.hom (j ≫ p.hom); let e := s ≫ j
 have w : ∀ m y, p ((e.hom ^ m) y) = p y := fun m => Nat.rec (fun _ => rfl) (fun _ i y => (i _).trans (p1_c (p1_K p.hom (j ≫ p.hom)) y)) m
 obtain ⟨m, _, q⟩ := p1_fs e fun n R r q t rq ht => d.symm ▸ find_min' x ⟨R, p1_m (r ≫ p.hom), p1_pr hP r q rq,
  (p1_s _).mpr fun z => let ⟨y, ey⟩ := (p1_s p.hom).mp hp z; ⟨t y, (p1_g p (ht y)).trans ((w n y).trans ey)⟩, rfl⟩
 exact (p1_s u).mpr fun y => let ⟨z, ez⟩ := q y; let ⟨a, ha⟩ := (s ((e.hom ^ m) z)).2
  ⟨a, ha.trans ((by rw [pow_succ']; rfl : e _ = (e.hom ^ (m + 1)) z).trans ez)⟩
private lemma p1_lv {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
 (f : V →ₗ[k] W) (h : Function.Injective f) : ∃ g : W →ₗ[k] V, ∀ v, g (f v) = v :=
 let ⟨g, e⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr h); ⟨g, LinearMap.congr_fun e⟩
private lemma p1_qf {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
 (T : U →ₗ[k] V) (f : Dual k U) (h : ∀ u, T u = 0 → f u = 0) : ∃ g : Dual k V, ∀ u, g (T u) = f u :=
 have c : f ∈ (ker T).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr h
 let ⟨g, e⟩ := T.range_dualMap_eq_dualAnnihilator_ker ▸ c
 ⟨g, LinearMap.congr_fun e⟩
private lemma p1_dn {V : Type*} [AddCommGroup V] [Module k V] {v : V} (h : v ≠ 0) : ∃ f : Dual k V, f v = 1 :=
 let ⟨g, e⟩ := p1_lv (LinearMap.toSpanSingleton k V v) fun a b (w : a • v = b • v) =>
  p1_8.mp ((smul_eq_zero.mp (by rw [sub_smul, w, sub_self])).resolve_right h)
 ⟨g, by simpa using e 1⟩
private lemma p1_ml {X Y W : p1_M k A} (f : X ⟶ Y) (hf : Mono f.hom) (u : W ⟶ Y)
 (h : ∀ w, ∃ x, f x = u w) : ∃ v : W ⟶ X, v ≫ f = u :=
 ⟨p1_m (monoLift f.hom u.hom (by ext w; obtain ⟨x, e⟩ := h w; exact (p1_g (π f.hom) e.symm).trans (p1_c (p1_O f.hom) x))),
  p1_u (monoLift_comp _ _ _)⟩
private lemma p1_ed {Y Z W : p1_M k A} (g : Y ⟶ Z) (hg : Epi g.hom) (u : Y ⟶ W)
 (h : ∀ y, g y = 0 → u y = 0) : ∃ v : Z ⟶ W, g ≫ v = u :=
 ⟨p1_m (epiDesc g.hom u.hom (by ext x; exact h _ (p1_c (p1_R g.hom) x))), p1_u (comp_epiDesc _ _ _)⟩
private lemma p1_nm {F G : p1_C k A} (a : F ⟶ G) : Mono a ↔ ∀ M, Function.Injective (a.app (op M)) :=
 ⟨fun _ M => (AddCommGrpCat.mono_iff_injective _).mp (((evaluation _ _).obj (op M)).map_mono a),
  fun h => have _ := fun X => (AddCommGrpCat.mono_iff_injective (a.app X)).mpr (h X.unop)
   NatTrans.mono_of_mono_app a⟩
private lemma p1_mz {F G : p1_C k A} (a : F ⟶ G) (h : ∀ M x, a.app (op M) x = 0 → x = 0) : Mono a :=
 (p1_nm a).mpr fun M => (AddMonoidHom.ker_eq_bot_iff _).mp ((AddSubgroup.eq_bot_iff_forall _).mpr (h M))
private lemma p1_ne {F G : p1_C k A} (a : F ⟶ G) : Epi a ↔ ∀ M, Surjective (a.app (op M)) :=
 ⟨fun _ M => (AddCommGrpCat.epi_iff_surjective _).mp (((evaluation _ _).obj (op M)).map_epi a),
  fun h => have _ := fun X => (AddCommGrpCat.epi_iff_surjective (a.app X)).mpr (h X.unop)
   NatTrans.epi_of_epi_app a⟩
private lemma p1_nc {F G H : p1_C k A} {a : F ⟶ G} {b : G ⟶ H} {c : F ⟶ H} (h : a ≫ b = c)
 (M : p1_M k A) (x : F.obj (op M)) : b.app (op M) (a.app _ x) = c.app _ x :=
 p1_c (p1_g (·.app (op M)) h) x
private lemma p1_nn {F G : p1_C k A} (a : F ⟶ G) {M N : p1_M k A} (f : M ⟶ N)
 (x : F.obj (op N)) : a.app (op M) (F.map f.op x) = G.map f.op (a.app _ x) := p1_c (a.naturality f.op) x
private lemma p1_nx {F G H : p1_C k A} (a : F ⟶ G) (b : G ⟶ H) (h : a ≫ b = 0) :
 (mk a b h).Exact ↔ ∀ M x, b.app (op M) x = 0 → ∃ y, a.app (op M) y = x :=
 ⟨fun x M => (ab_exact_iff _).mp (x.map ((evaluation _ _).obj (op M))), fun p => by
  rw [exact_iff_epi_kernel_lift, p1_ne]; intro M z; obtain ⟨y, e⟩ := p M _ (p1_nc (p1_R b) M z)
  exact ⟨y, (p1_nm (ι b)).mp inferInstance M ((p1_nc (lift_ι b a h) M y).trans e)⟩⟩
private lemma p1_nd {F G H : p1_C k A} (q : F ⟶ G) (hq : Epi q) (a : F ⟶ H)
 (h : ∀ M x, q.app (op M) x = 0 → a.app (op M) x = 0) : ∃ b : G ⟶ H, q ≫ b = a :=
 ⟨epiDesc q a (by ext M z; exact h M.unop _ (p1_nc (p1_R q) _ z)), comp_epiDesc _ _ _⟩
private lemma p1_za (G : AddCommGrpCat.{0}) : IsZero G ↔ ∀ x : G, x = 0 :=
 (iff_id_eq_zero G).trans ⟨fun h => p1_c h, fun h => by ext x; exact h x⟩
private lemma p1_mc {F : p1_C k A} {Y X : p1_M k A} (u : Y ⟶ X) (q : p1_y.obj X ⟶ F)
 (s : ∀ M, Surjective (q.app (op M))) (w : ∀ M g, q.app (op M) g = 0 ↔ ∃ h, h ≫ u = g) : IsCoherentFunctor F :=
 have z : p1_y.map u ≫ q = 0 := by ext M g; exact (w M.unop _).mpr ⟨g, rfl⟩
 ⟨⟨fun {U V f g} => by
  ext x; obtain ⟨y, rfl⟩ := s U.unop x
  have n : ∀ t : U ⟶ V, (F.map t).hom (q.app U y) = q.app V (t.unop ≫ y) := fun t => (p1_c (q.naturality t) y).symm
  exact (n (f + g)).trans (((p1_g (q.app V) (add_comp _ _ _ f.unop g.unop y)).trans (p1_3 (q.app V).hom _ _)).trans (congrArg₂ _ (n f).symm (n g).symm))⟩,
  Y, X, u, q, z, (p1_ne q).mpr s, (p1_nx _ _ z).mpr fun M g => (w M g).mp⟩
private lemma p1_uc {F : p1_C k A} (h : IsCoherentFunctor F) : ∃ (Y X : p1_M k A) (u : Y ⟶ X)
 (q : p1_y.obj X ⟶ F), (∀ M, Surjective (q.app (op M))) ∧ ∀ M g, q.app (op M) g = 0 ↔ ∃ r, r ≫ u = g :=
 let ⟨_, Y, X, u, q, z, e, x⟩ := h
 ⟨Y, X, u, q, (p1_ne q).mp e, fun M g => ⟨(p1_nx _ _ z).mp x M g, fun ⟨r, c⟩ => c ▸ p1_nc z M r⟩⟩
private lemma p1_ya {F : p1_C k A} {X M : p1_M k A} (q : p1_y.obj X ⟶ F) (g : M ⟶ X) :
 q.app (op M) g = F.map g.op (q.app _ (𝟙 X)) := (p1_g (q.app _) (comp_id g).symm).trans (p1_nn q g _)
private lemma p1_yl {F G : p1_C k A} {X Y : p1_M k A} (p : p1_y.obj X ⟶ F) (q : p1_y.obj Y ⟶ G)
 (h : Surjective (q.app (op X))) (a : F ⟶ G) : ∃ w : X ⟶ Y, ∀ M f, a.app (op M) (p.app _ f) = q.app _ (f ≫ w) :=
 let ⟨w, e⟩ := h (a.app _ (p.app _ (𝟙 X))); ⟨w, fun _ f => by rw [p1_ya p f, p1_nn a f, ← e]; exact (p1_nn q f w).symm⟩
private lemma p1_bd {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {T X Y Z : C}
 (u : T ⟶ X ⊞ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : u ≫ desc f g = (u ≫ fst) ≫ f + (u ≫ snd) ≫ g := by
 rw [← id_comp (desc f g), ← total]; simp only [add_comp, comp_add, assoc, inl_desc, inr_desc]
private lemma p1_pb {X Y Z : p1_M k A} (f : X ⟶ Z) (g : Y ⟶ Z) : ∃ (W : p1_M k A) (a : W ⟶ X)
 (b : W ⟶ Y), a ≫ f = b ≫ g ∧ ∀ M (r : M ⟶ X) (s : M ⟶ Y), r ≫ f = s ≫ g → ∃ u, u ≫ a = r :=
 let d : p1_fb X Y ⟶ Z := p1_m (desc f.hom (-g.hom))
 ⟨p1_fk d, p1_m (ι d.hom ≫ fst), p1_m (ι d.hom ≫ snd),
  p1_u (eq_of_sub_eq_zero (by simpa [comp_neg, sub_eq_add_neg] using (p1_bd (ι d.hom) f.hom (-g.hom)).symm.trans (p1_R d.hom))),
  fun _ r s h => ⟨p1_m (kernel.lift d.hom (lift r.hom s.hom) (by simp [d, comp_neg, show r.hom ≫ f.hom = _ from p1_h h])), p1_u (by simp)⟩⟩
private abbrev p1_tc {F G : p1_S k A} (a : F ⟶ G) : p1_S k A :=
 ⟨cokernel a.hom, by
  obtain ⟨_, X, _, p, sp, _⟩ := p1_uc F.2.1; obtain ⟨V, Y, v, q, sq, kq⟩ := p1_uc G.2.1
  obtain ⟨w, hw⟩ := p1_yl p q (sq X) a.hom; have s := (p1_ne (π a.hom)).mp inferInstance
  refine ⟨p1_mc (p1_m (desc w.hom v.hom) : p1_fb X V ⟶ Y) (q ≫ π a.hom) (fun M => (s M).comp (sq M))
   (fun M g => ⟨fun h => ?_, fun ⟨h, e⟩ => ?_⟩), fun P c => (p1_za _).mpr fun z =>
    let ⟨y, e⟩ := s P z; e ▸ ((p1_za _).mp (G.2.2 P c) y).symm ▸ p1_0 _⟩
  · obtain ⟨x, hx⟩ := (p1_nx _ _ (p1_O _)).mp (p1_cx a.hom) M _ h; obtain ⟨f', rfl⟩ := sp M x; let f : M ⟶ X := f'
    let gm : M ⟶ Y := g; obtain ⟨t, ht⟩ := (kq M (gm - f ≫ w)).mp ((map_sub (q.app _).hom gm (f ≫ w)).trans (p1_8.mpr (hx.symm.trans (hw M f))))
    exact ⟨p1_m (lift f.hom t.hom), p1_u (lift_desc.trans (eq_add_of_sub_eq' (p1_h ht).symm).symm)⟩
  · subst e; rw [show h ≫ p1_m (desc w.hom v.hom) = p1_m (h.hom ≫ fst) ≫ w + p1_m (h.hom ≫ snd) ≫ v from p1_u (p1_bd _ _ _)]
    exact (p1_g ((π a.hom).app _) ((p1_3 (q.app _).hom _ _).trans
     (by rw [(kq M _).mpr ⟨_, rfl⟩, add_zero, ← hw M (p1_m (h.hom ≫ fst))]))).trans (p1_nc (p1_O a.hom) M _)⟩
private abbrev p1_tk {F G : p1_S k A} (a : F ⟶ G) : p1_S k A :=
 ⟨kernel a.hom, by
  obtain ⟨U, X, u, p, sp, kp⟩ := p1_uc F.2.1; obtain ⟨_, Y, v, q, sq, kq⟩ := p1_uc G.2.1
  obtain ⟨w, hw⟩ := p1_yl p q (sq X) a.hom
  obtain ⟨Z, f1, f2, hf, u0⟩ := p1_pb w v; obtain ⟨_, t1, t2, ht, u1⟩ := p1_pb f1 u
  have c : (p1_y.map f1 ≫ p) ≫ a.hom = 0 := by
   ext M (z : M.unop ⟶ Z); exact (hw _ _).trans ((kq _ _).mpr ⟨z ≫ f2, by change _ = (z ≫ f1) ≫ w; rw [assoc, assoc, hf]⟩)
  have i := (p1_nm (ι a.hom)).mp inferInstance; have d := p1_nc (lift_ι a.hom _ c)
  refine ⟨p1_mc t1 (kernel.lift a.hom _ c) (fun M x => ?_) (fun M z =>
   ⟨fun e => let ⟨s, r⟩ := (kp M _).mp ((d M z).symm.trans (e.symm ▸ p1_0 _)); u1 M z s r.symm,
    fun ⟨y, e⟩ => e ▸ i M ((d M _).trans (((kp M _).mpr ⟨y ≫ t2, by change _ = (y ≫ t1) ≫ f1; rw [assoc, assoc, ht]⟩).trans (p1_0 _).symm))⟩),
   fun P e => (p1_za _).mpr fun x => i P (((p1_za _).mp (F.2.2 P e) _).trans (p1_0 _).symm)⟩
  obtain ⟨f, e⟩ := sp M ((ι a.hom).app _ x)
  obtain ⟨b, r⟩ := (kq M _).mp ((hw M f).symm.trans (e.symm ▸ p1_nc (p1_R a.hom) M x))
  obtain ⟨z, o⟩ := u0 M f b r.symm; exact ⟨z, i M ((d M z).trans ((p1_g (p.app _) o).trans e))⟩⟩
private def p1_kl2 {F G : p1_S k A} (a : F ⟶ G) :
 IsLimit (KernelFork.ofι (p1_m (ι a.hom) : p1_tk a ⟶ F) (p1_u (p1_R a.hom))) :=
 KernelFork.IsLimit.ofι _ _ (fun u h => p1_m (kernel.lift a.hom u.hom (p1_h h))) (fun _ _ => p1_u (by simp))
  fun _ _ _ m => p1_u ((p1_6 (ι a.hom)).mp ((p1_h m).trans (lift_ι _ _ _).symm))
private lemma p1_id {C : Type*} [Category C] [Abelian C] {F G H : C} (f : F ⟶ G) (u : F ⟶ H)
 (h : ι f ≫ u = 0) : ∃ v : Abelian.image f ⟶ H, Abelian.factorThruImage f ≫ v = u := by
 have z : ι (Abelian.factorThruImage f) ≫ f = 0 := by
  conv_lhs => rhs; rw [← Abelian.image.fac f]
  rw [← assoc, p1_R, zero_comp]
 exact ⟨epiDesc _ u (by rw [← lift_ι f _ z, assoc, h, comp_zero]), comp_epiDesc _ _ _⟩
private abbrev p1_ab (k A : Type) [Field k] [Ring A] [Algebra k A] : Abelian (p1_S k A) := by
 have nb : ∀ {F G : p1_C k A} M {a b : (F ⊞ G).obj (op M)},
  (fst : F ⊞ G ⟶ F).app _ a = (fst : F ⊞ G ⟶ F).app _ b →
  (snd : F ⊞ G ⟶ G).app _ a = (snd : F ⊞ G ⟶ G).app _ b → a = b := fun {F G} M {a b} x y => by
  have t : ∀ z, (inl : F ⟶ _).app _ ((fst : _ ⟶ F).app _ z) + (inr : G ⟶ _).app _ ((snd : _ ⟶ G).app _ z) = z :=
   p1_c (p1_g (fun h : F ⊞ G ⟶ F ⊞ G => h.app (op M)) total)
  rw [← t a, ← t b, x, y]
 let tb : p1_S k A → p1_S k A → p1_S k A := fun F G => ⟨F.obj ⊞ G.obj, by
  obtain ⟨U, X, u, p, sp, kp⟩ := p1_uc F.2.1; obtain ⟨V, Y, v, q, sq, kq⟩ := p1_uc G.2.1
  let l1 := p1_y.map (p1_m fst : p1_fb X Y ⟶ X) ≫ p; let l2 := p1_y.map (p1_m snd : p1_fb X Y ⟶ Y) ≫ q
  have e1 := p1_nc (lift_fst l1 l2); have e2 := p1_nc (lift_snd l1 l2)
  refine ⟨p1_mc (p1_m (biprod.map u.hom v.hom) : p1_fb U V ⟶ _) (lift l1 l2) (fun M z =>
    let ⟨a, x⟩ := sp M ((fst : _ ⟶ F.obj).app _ z); let ⟨b, y⟩ := sq M ((snd : _ ⟶ G.obj).app _ z)
    ⟨p1_m (lift a.hom b.hom), nb M ((e1 M _).trans ((p1_g (p.app _) (p1_u (lift_fst _ _))).trans x))
     ((e2 M _).trans ((p1_g (q.app _) (p1_u (lift_snd _ _))).trans y))⟩)
   (fun M g => ⟨fun h =>
     let ⟨a, x⟩ := (kp M _).mp ((e1 M g).symm.trans (h.symm ▸ p1_0 _))
     let ⟨b, y⟩ := (kq M _).mp ((e2 M g).symm.trans (h.symm ▸ p1_0 _))
     ⟨p1_m (lift a.hom b.hom), p1_u (by apply biprod.hom_ext <;> [exact (by simp : (lift a.hom b.hom ≫ biprod.map u.hom v.hom) ≫ fst = _).trans (p1_h x); exact (by simp : (lift a.hom b.hom ≫ biprod.map u.hom v.hom) ≫ snd = _).trans (p1_h y)])⟩,
    fun ⟨h, e⟩ => e ▸ nb M
     ((e1 M _).trans (((kp M _).mpr ⟨p1_m (h.hom ≫ fst), p1_u ((assoc _ _ _).trans (p1_g (h.hom ≫ ·) (map_fst _ _).symm))⟩).trans (p1_0 _).symm))
     ((e2 M _).trans (((kq M _).mpr ⟨p1_m (h.hom ≫ snd), p1_u ((assoc _ _ _).trans (p1_g (h.hom ≫ ·) (map_snd _ _).symm))⟩).trans (p1_0 _).symm))⟩),
   fun P c => (p1_za _).mpr fun z => nb P (((p1_za _).mp (F.2.2 P c) _).trans (p1_0 _).symm)
    (((p1_za _).mp (G.2.2 P c) _).trans (p1_0 _).symm)⟩⟩
 let z : p1_S k A := ⟨{ obj _ := .of PUnit, map _ := 0 }, p1_mc (0 : p1_f0 k A ⟶ p1_f0 k A) 0
  (fun _ ⟨⟩ => ⟨0, rfl⟩) (fun _ _ => ⟨fun _ => ⟨0, p1_u (hom_ext (p1_e fun _ => rfl))⟩, fun _ => rfl⟩),
  fun _ _ => (p1_za _).mpr fun ⟨⟩ => rfl⟩
 haveI := IsTerminal.hasTerminal ((iff_id_eq_zero z).mpr (by ext _ ⟨⟩)).isTerminal
 haveI : ∀ F G : p1_S k A, HasLimit (pair F G) := fun F G =>
  .mk ⟨BinaryFan.mk (P := tb F G) (p1_m fst) (p1_m snd), BinaryFan.IsLimit.mk _
   (fun f g => p1_m (lift f.hom g.hom)) (fun _ _ => p1_u (lift_fst _ _)) (fun _ _ => p1_u (lift_snd _ _))
   fun _ _ _ a b => p1_u (by apply biprod.hom_ext <;> [exact (p1_h a).trans (lift_fst _ _).symm; exact (p1_h b).trans (lift_snd _ _).symm])⟩
 haveI := hasBinaryProducts_of_hasLimit_pair (p1_S k A)
 haveI : HasFiniteProducts (p1_S k A) := hasFiniteProducts_of_has_binary_and_terminal
 exact Abelian.mk' fun {_ _} a => let c : _ ⟶ p1_tc a := p1_m (π a.hom)
  ⟨⟨_, p1_kl2 a, _, CokernelCofork.IsColimit.ofπ c (p1_u (p1_O a.hom))
    (fun u h => p1_m (cokernel.desc a.hom u.hom (p1_h h))) (fun _ _ => p1_u (π_desc _ _ _))
    (fun _ _ _ m => p1_u ((p1_7 (π a.hom)).mp ((p1_h m).trans (π_desc _ _ _).symm))),
   p1_tk c, p1_m (Abelian.factorThruImage a.hom), p1_u ((p1_6 (Abelian.image.ι a.hom)).mp (by simp)),
   CokernelCofork.IsColimit.ofπ _ _ (fun u h => p1_m (p1_id a.hom u.hom (p1_h h)).choose)
    (fun u h => p1_u (p1_id a.hom u.hom (p1_h h)).choose_spec)
    (fun u h _ m => p1_u ((p1_7 (Abelian.factorThruImage a.hom)).mp ((p1_h m).trans (p1_id a.hom u.hom (p1_h h)).choose_spec.symm))),
   p1_m (ι _), p1_u (p1_R _), p1_kl2 c, p1_u (Abelian.image.fac a.hom)⟩⟩
private lemma p1_tm {F G : p1_S k A} (a : F ⟶ G) : Mono a ↔ Mono a.hom :=
 ⟨fun h => p1_mz a.hom fun M x e => let ⟨w, r⟩ := (p1_nx _ _ (p1_R a.hom)).mp (p1_kx a.hom) M x e
  r.symm.trans (p1_c (p1_g (·.app (op M)) (p1_h ((@p1_6 _ _ _ _ _ a h (p1_m (ι a.hom) : p1_tk a ⟶ F) 0).mp (p1_u ((p1_R a.hom).trans zero_comp.symm))))) w),
  fun _ => ⟨fun _ _ h => p1_u ((p1_6 a.hom).mp (p1_h h))⟩⟩
private lemma p1_te {F G : p1_S k A} (a : F ⟶ G) : Epi a ↔ Epi a.hom :=
 ⟨fun h => (p1_ne a.hom).mpr fun M y => (p1_nx _ _ (p1_O a.hom)).mp (p1_cx a.hom) M y
  (p1_c (p1_g (·.app (op M)) (p1_h ((@p1_7 _ _ _ _ _ a h (p1_m (π a.hom) : G ⟶ p1_tc a) 0).mp (p1_u ((p1_O a.hom).trans comp_zero.symm))))) y),
  fun _ => ⟨fun _ _ h => p1_u ((p1_7 a.hom).mp (p1_h h))⟩⟩
private lemma p1_dm (F : p1_S k A) (d : ℕ) :
 HasStableFunctorInjDimLE F d ↔ @HasInjectiveDimLE _ _ (p1_ab k A) F d := by
 let _ := p1_ab k A
 have w : ∀ {X Y Z : p1_S k A} (a : X ⟶ Y) (b : Y ⟶ Z) (h : a ≫ b = 0),
  (mk a b h).Exact ↔ (mk a.hom b.hom (p1_h h)).Exact := fun a b h => by
  let e := (kernelIsKernel b).conePointUniqueUpToIso (p1_kl2 b)
  let j : p1_tk b ⟶ _ := p1_m (ι b.hom); let u : _ ⟶ p1_tk b := p1_m (kernel.lift b.hom a.hom (p1_h h))
  have _ := (p1_tm j).mpr (inferInstance : Mono j.hom)
  have c : kernel.lift b a h ≫ e.hom = u := (p1_6 j).mp (by
   have r : e.hom ≫ j = ι b := (kernelIsKernel b).conePointUniqueUpToIso_hom_comp (p1_kl2 b) .zero; rw [assoc, r, lift_ι]; exact p1_u (lift_ι _ _ _).symm)
  rw [exact_iff_epi_kernel_lift, exact_iff_epi_kernel_lift]; change Epi (kernel.lift b a h) ↔ Epi u.hom
  rw [← p1_te u, ← c]; exact ⟨fun _ => epi_comp _ _, fun r => by simpa using @epi_comp _ _ _ _ _ _ r e.inv inferInstance⟩
 exact ⟨fun ⟨E, a, b, c, f, i, v, m, x, y⟩ => ⟨E, a, b, p1_u c, fun n => p1_u (f n), i, v, (p1_tm a).mpr m, (w _ _ _).mpr x, fun n => (w _ _ _).mpr (y n)⟩,
  fun ⟨E, a, b, c, f, i, v, m, x, y⟩ => ⟨E, a, b, p1_h c, fun n => p1_h (f n), i, v, (p1_tm a).mp m, (w _ _ _).mp x, fun n => (w _ _ _).mp (y n)⟩⟩
private def p1_sr (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (M : p1_M k A) : k →+* End M :=
 let g := algebraMap k Aᵐᵒᵖ
 have e : ∀ {u v : End M}, (∀ m, (u : M ⟶ M).hom m = (v : M ⟶ M).hom m) → u = v := fun h => p1_u (hom_ext (p1_e h))
 { toFun c := p1_m (ofHom ⟨⟨(g c • ·), smul_add _⟩, fun a m => by change g c • (a • m) = a • (g c • m); rw [← mul_smul, ← mul_smul, commutes]⟩)
   map_one' := e fun _ => by simp [g]
   map_mul' a b := e fun m => (p1_g (· • m) (g.map_mul a b)).trans (mul_smul _ _ m)
   map_zero' := e fun _ => by simp [g]
   map_add' a b := e fun m => (p1_g (· • m) (g.map_add a b)).trans (add_smul _ _ m) }
private lemma p1_sc (c : k) {M N : p1_M k A} (f : M ⟶ N) : p1_sr k M c ≫ f = f ≫ p1_sr k N c :=
 p1_u (hom_ext (p1_e (f.hom.hom.map_smul _)))
private abbrev p1_fk2 (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (F : p1_C k A)
 [F.Additive] (M : p1_M k A) : Module k (F.obj (op M)) :=
 let r : k → (M ⟶ M) := p1_sr k M
 { smul c x := F.map (r c).op x
   one_smul x := (p1_g (F.map ·.op x) (p1_sr k M).map_one).trans (p1_c (F.map_id _) x)
   mul_smul a b x := (p1_g (F.map ·.op x) ((p1_g r (mul_comm a b)).trans ((p1_sr k M).map_mul b a))).trans (p1_c (F.map_comp _ _) x)
   smul_zero c := p1_0 (F.map (r c).op).hom
   smul_add c := p1_3 (F.map (r c).op).hom
   add_smul a b x := (p1_g (F.map ·.op x) ((p1_sr k M).map_add a b)).trans (p1_c (F.map_add (f := (r a).op) (g := (r b).op)) x)
   zero_smul x := (p1_g (F.map ·.op x) (p1_sr k M).map_zero).trans (p1_c (F.map_zero _ _) x) }
private abbrev p1_hk (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (M N : p1_M k A) :
 Module k (M ⟶ N) := p1_fk2 k (p1_y.obj N) M
private def p1_ak (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] {F G : p1_C k A}
 [F.Additive] [G.Additive] (a : F ⟶ G) (M : p1_M k A) : p1_L k (p1_fk2 k F M) (p1_fk2 k G M) :=
 letI := p1_fk2 k F M; letI := p1_fk2 k G M; ⟨⟨a.app (op M), p1_3 (a.app _).hom⟩, fun c x => p1_nn a (p1_sr k M c) x⟩
private lemma p1_hf (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (M N : p1_M k A) :
 @Module.Finite k (M ⟶ N) _ _ (p1_hk k M N) :=
 let _ := p1_km k M.obj; let _ := p1_km k N.obj; let _ := p1_hk k M N
 have _ : Module.Finite k M.obj := M.2; have _ : Module.Finite k N.obj := N.2
 of_injective (⟨⟨fun f => p1_kl k f.hom, fun _ _ => rfl⟩, fun c f => p1_e fun m => f.hom.hom.map_smul (algebraMap k Aᵐᵒᵖ c) m⟩ :
  (M ⟶ N) →ₗ[k] M.obj →ₗ[k] N.obj) fun _ _ h => p1_u (hom_ext (p1_e fun m => LinearMap.congr_fun h m))
private def p1_ck {Y X : p1_M k A} (p : Y ⟶ X) (hp : Epi p.hom) :
 Σ F : p1_S k A, { q : p1_y.obj X ⟶ F.obj // Epi q ∧ ∃ h : p1_y.map p ≫ q = 0, (mk (p1_y.map p) q h).Exact } :=
 let q := π (p1_y.map p); let s := (p1_ne q).mp inferInstance
 have w : ∀ M g, q.app (op M) g = 0 ↔ ∃ h, h ≫ p = g := fun M g =>
  ⟨(p1_nx _ q (p1_O _)).mp (p1_cx _) M g, fun ⟨h, e⟩ => e ▸ p1_nc (p1_O (p1_y.map p)) M h⟩
 ⟨⟨_, p1_mc p q s w, fun Q _ => (p1_za _).mpr fun x =>
  let ⟨g, e⟩ := s Q x; e ▸ (w Q g).mpr ⟨p1_m (p1_H g.hom p.hom), p1_u (p1_K _ _)⟩⟩, ⟨q, inferInstance, p1_O _, p1_cx _⟩⟩
private lemma p1_sh [Module.Finite k A] (X : p1_M k A) : ∃ F : p1_S k A, IsStableHomFunctor X F :=
 let ⟨r, p, e⟩ := p1_fe X; let S := p1_ck p e
 ⟨S.1, S.2.1, (p1_ne S.2.1).mp S.2.2.1, fun M g =>
  ⟨fun h => let ⟨u, c⟩ := (p1_nx _ _ S.2.2.2.choose).mp S.2.2.2.choose_spec M g h; ⟨_, p1_fp r, u.hom, p.hom, p1_h c⟩,
   fun h => let ⟨u, c⟩ := (p1_pf (p1_fp r) p.hom e g.hom).mp h
    (p1_u c : p1_m u ≫ p = g) ▸ p1_nc S.2.2.2.choose M (p1_m u)⟩⟩
private lemma p1_sv [Module.Finite k A] {X M : p1_M k A} (G : p1_S k A) (y : G.obj.obj (op X)) (g : M ⟶ X)
 (h : p1_p g.hom) : G.obj.map g.op y = 0 := by
 obtain ⟨r, p, e⟩ := p1_fe X; obtain ⟨u, c⟩ := (p1_pf (p1_fp r) p.hom e g.hom).mp h
 rw [show g = p1_m u ≫ p from p1_u c.symm, op_comp, G.obj.map_comp]
 exact (p1_g (G.obj.map (p1_m u).op) ((p1_za _).mp (G.2.2 _ (p1_fp r)) _)).trans (p1_0 _)
private lemma p1_sl2 [Module.Finite k A] {X : p1_M k A} {F : p1_S k A} (q : p1_y.obj X ⟶ F.obj)
 (s : ∀ M, Surjective (q.app (op M))) (w : ∀ M g, q.app (op M) g = 0 ↔ p1_p g.hom)
 (G : p1_S k A) (y : G.obj.obj (op X)) :
 ∃ a : F ⟶ G, ∀ M g, a.hom.app (op M) (q.app _ g) = G.obj.map g.op y :=
 have _ := G.2.1.1
 let ⟨b, h⟩ := p1_nd q ((p1_ne q).mpr s)
  { app M := p1_a (mk' (fun g : M.unop ⟶ X => G.obj.map g.op y) fun u v => p1_c (G.obj.map_add (f := u.op) (g := v.op)) y)
    naturality _ _ f := by ext g; exact p1_c (G.obj.map_comp (g : _ ⟶ X).op f) y }
  fun M g h => p1_sv G y g ((w M g).mp h)
 ⟨p1_m b, p1_nc h⟩
private lemma p1_se2 {X : p1_M k A} {F G : p1_S k A} (q : p1_y.obj X ⟶ F.obj)
 (s : ∀ M, Surjective (q.app (op M))) {a b : F ⟶ G}
 (h : a.hom.app (op X) (q.app _ (𝟙 X)) = b.hom.app _ (q.app _ (𝟙 X))) : a = b := by
 ext M x; obtain ⟨g, rfl⟩ := s M.unop x; rw [p1_ya q g, p1_nn a.hom g, p1_nn b.hom g, h]
private lemma p1_sp [Module.Finite k A] {X : p1_M k A} {F : p1_S k A} (h : IsStableHomFunctor X F) :
 Projective F := let ⟨q, s, w⟩ := h; ⟨fun {G _} a p e => by
 obtain ⟨z, c⟩ := (p1_ne p.hom).mp ((p1_te p).mp e) X (a.hom.app _ (q.app _ (𝟙 X)))
 obtain ⟨b, r⟩ := p1_sl2 q s w _ z
 exact ⟨b, p1_se2 q s (by change p.hom.app _ (b.hom.app _ _) = _; rw [r X (𝟙 X), op_id, G.obj.map_id]; exact c)⟩⟩
private lemma p1_s0 {X : p1_M k A} {F : p1_S k A} (h : IsStableHomFunctor X F) :
 IsZero F ↔ Projective X.obj := let ⟨q, s, w⟩ := h; (iff_id_eq_zero F).trans
 ⟨fun e => let ⟨_, P, a, b, r⟩ := (w X (𝟙 X)).mp (p1_c (p1_g (·.app (op X)) (p1_h e)) (q.app _ (𝟙 X))); p1_pr P a b r,
  fun P => by ext M x; obtain ⟨g, rfl⟩ := s M.unop x; exact (w _ g).mpr ⟨_, P, g.hom, 𝟙 _, comp_id _⟩⟩
private lemma p1_si [Module.Finite k A] {X : p1_M k A} {F : p1_S k A} (h : IsStableHomFunctor X F)
 (i : p1_d X.obj) : p1_d F.obj ↔ ¬Projective X.obj :=
 p1_le i (p1_s0 h) fun _ => let ⟨q, s, w⟩ := h
  let l : End X → End F := fun f => (p1_sl2 q s w F (q.app _ f)).choose
  have c : ∀ f : End X, (l f).hom.app (op X) (q.app _ (𝟙 X)) = q.app _ f :=
   fun f => ((p1_sl2 q s w F (q.app _ f)).choose_spec X (𝟙 X)).trans ((p1_nn q (𝟙 X) f).symm.trans (p1_g (q.app _) (id_comp f)))
  ⟨{ toFun := l, map_one' := p1_se2 q s (c _),
     map_zero' := p1_se2 q s ((c 0).trans (p1_0 (q.app _).hom)),
     map_add' a b := p1_se2 q s ((c _).trans ((p1_3 (q.app _).hom a b).trans (congrArg₂ _ (c a).symm (c b).symm))),
     map_mul' a b := p1_se2 q s ((c _).trans (by
      change _ = (l a).hom.app _ ((l b).hom.app _ _); rw [c b, (p1_sl2 q s w F (q.app _ a)).choose_spec X b, ← p1_nn q b a]; rfl)) },
   fun a => let ⟨f, e⟩ := s X (a.hom.app _ (q.app _ (𝟙 X))); ⟨f, p1_se2 (b := a) q s ((c f).trans e)⟩⟩
private lemma p1_ep [Module.Finite k A] (G : p1_S k A) : ∃ (P : p1_S k A) (p : P ⟶ G), Projective P ∧ Epi p := by
 obtain ⟨_, X, _, r, sr, _⟩ := p1_uc G.2.1; obtain ⟨P, h⟩ := p1_sh X; have c := p1_sp h
 obtain ⟨q, s, w⟩ := h; obtain ⟨p, e⟩ := p1_sl2 q s w G (r.app _ (𝟙 X))
 exact ⟨P, p, c, (p1_te p).mpr ((p1_ne p.hom).mpr fun M z =>
  let ⟨g, d⟩ := sr M z; ⟨q.app _ g, (e M g).trans ((p1_ya r g).symm.trans d)⟩)⟩
section
variable [Module.Finite k A]
private abbrev p1_cm (k A : Type) [Field k] [Ring A] [Algebra k A] : Module Aᵐᵒᵖ (Dual k A) where
 smul a f := ⟨⟨fun x => f (a.unop * x), fun _ _ => by rw [mul_add, p1_3]⟩,
  fun c x => (p1_g f (mul_smul_comm c a.unop x)).trans (f.map_smul c _)⟩
 one_smul f := p1_e fun x => p1_g f (one_mul x)
 mul_smul a b f := p1_e fun x => p1_g f (mul_assoc b.unop a.unop x)
 smul_zero _ := rfl
 smul_add _ _ _ := rfl
 add_smul a b f := p1_e fun x => (p1_g f (add_mul a.unop b.unop x)).trans (p1_3 f _ _)
 zero_smul f := p1_e fun x => (p1_g f (zero_mul x)).trans (p1_0 f)
private abbrev p1_co (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] (r : ℕ) : p1_M k A :=
 letI := p1_cm k A
 ⟨of Aᵐᵒᵖ (Fin r → Dual k A), p1_mf fun c u => funext fun i => p1_e fun x =>
  (p1_g (u i) (smul_def c x).symm).trans ((u i).map_smul c x)⟩
omit [Module.Finite k A] in
private lemma p1_os {M : ModuleCat.{0} Aᵐᵒᵖ} (c : k) (a : A) (m : M) :
 p1_r (c • a) • m = algebraMap k Aᵐᵒᵖ c • (p1_r a • m) := by
 change MulOpposite.op _ • m = _; rw [smul_def, commutes, op_mul, mul_smul]; rfl
private def p1_cl {r : ℕ} {M : ModuleCat.{0} Aᵐᵒᵖ}
 (u : Fin r → p1_L k (Y := k) (p1_km k M) inferInstance) : M ⟶ (p1_co k A r).obj :=
 letI := p1_km k M; letI := p1_cm k A
 ofHom ⟨⟨fun m i => ⟨⟨fun x => u i (p1_r x • m), fun a b => by change u i (MulOpposite.op (a + b) • m) = _; rw [MulOpposite.op_add, add_smul, p1_3]⟩,
   fun c x => (p1_g (u i) (p1_os c x m)).trans ((u i).map_smul c _)⟩,
  fun x y => funext fun i => p1_e fun _ => (p1_g (u i) (smul_add _ x y)).trans (p1_3 (u i) _ _)⟩,
  fun b m => funext fun i => p1_e fun _ => p1_g (u i) (by rw [smul_smul]; exact p1_g (· • m) (unop_injective rfl))⟩
private lemma p1_cs {r : ℕ} {M : ModuleCat.{0} Aᵐᵒᵖ} (F : M ⟶ (p1_co k A r).obj) (i : Fin r) (c : k) (m : M) :
 (F (algebraMap k Aᵐᵒᵖ c • m) : Fin r → Dual k A) i 1 = c * (F m : Fin r → Dual k A) i 1 :=
 let _ := p1_cm k A;  (p1_g (fun z : Fin r → Dual k A => z i 1) (F.hom.map_smul _ m)).trans
  ((p1_g ((F m : Fin r → Dual k A) i) (smul_def c (1 : A)).symm).trans (((F m : Fin r → Dual k A) i).map_smul c 1))
private lemma p1_ci (r : ℕ) : Injective (p1_co k A r).obj := ⟨fun {N M} g u _ => by
 let _ := p1_km k N; let _ := p1_km k M; let _ := p1_cm k A
 obtain ⟨s, h⟩ := p1_lv (p1_kl k u) ((p1_i u).mp inferInstance)
 exact ⟨p1_cl fun i => (⟨⟨fun n => g n i 1, fun _ _ => by rw [p1_3]; rfl⟩, p1_cs g i⟩ : Dual k N).comp s,
  hom_ext (p1_e fun n => funext fun i => p1_e fun x =>
   (p1_g (fun z => g z i 1) ((p1_g s (u.hom.map_smul _ n).symm).trans (h (p1_r x • n)))).trans
    ((p1_g (fun z : Fin r → Dual k A => z i 1) (g.hom.map_smul (p1_r x) n)).trans (p1_g (g n i) (mul_one x))))⟩⟩
private def p1_aj (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A] {r : ℕ}
 (M : p1_M k A) : letI := p1_hk k M (p1_co k A r); letI := p1_hk k (p1_fr k A r) M
 (M ⟶ p1_co k A r) ≃ₗ[k] Dual k (p1_fr k A r ⟶ M) :=
 letI := p1_km k M.obj; letI := p1_cm k A; letI := p1_hk k M (p1_co k A r); letI := p1_hk k (p1_fr k A r) M
 let f : Fin r → M.obj → (p1_fr k A r ⟶ M) := fun i m =>
  p1_m (ofHom ⟨⟨fun v => v i • m, fun _ _ => add_smul _ _ m⟩, fun _ _ => mul_smul _ _ m⟩)
 let v : Dual k (p1_fr k A r ⟶ M) → (M ⟶ p1_co k A r) := fun l =>
  p1_m (p1_cl fun i => ⟨⟨fun m => l (f i m), fun a b => (p1_g l (by ext w; exact smul_add (w i) a b)).trans (p1_3 l _ _)⟩,
   fun c m => (p1_g l (p1_u (hom_ext (p1_e fun w => by
    have e1 : (f i (c • m)).hom w = w i • (algebraMap k Aᵐᵒᵖ c • m) := rfl
    have e2 : (c • f i m).hom w = (algebraMap k Aᵐᵒᵖ c * w i) • m := rfl
    exact e1.trans (((mul_smul (w i) (algebraMap k Aᵐᵒᵖ c) m).symm.trans
     (p1_g (· • m) (commutes c (w i)).symm)).trans e2.symm))))).trans (l.map_smul c _)⟩)
 let t : (M ⟶ p1_co k A r) →ₗ[k] Dual k (p1_fr k A r ⟶ M) :=
  ⟨⟨fun F => ⟨⟨fun g => ∑ i, F (g (single i 1)) i 1,
    fun a b => (p1_4 rfl fun i _ => by change F (a _ + b _) i 1 = _; rw [p1_3]; rfl).trans p1_2⟩,
    fun c g => by dsimp; exact (p1_4 rfl fun i _ => (p1_g (fun z => F z i 1)
     (g.hom.hom.map_smul (algebraMap k Aᵐᵒᵖ c) _)).trans (p1_cs F.hom i c _)).trans (mul_sum _ _ _).symm⟩,
   fun _ _ => p1_e fun _ => by dsimp; exact p1_2⟩,
   fun c F => p1_e fun _ => by dsimp; exact (p1_4 rfl fun i _ => p1_cs F.hom i c _).trans (mul_sum _ _ _).symm⟩
 have li : LeftInverse v t := fun F => p1_u (hom_ext (p1_e fun m => funext fun i => p1_e fun x =>
   (sum_eq_single i (fun j _ h => by
    change F ((single j (1 : Aᵐᵒᵖ) : Fin r → _) i • _) j 1 = 0; rw [single_eq_of_ne' h, zero_smul, p1_0]; rfl)
    (fun h => (h (mem_univ i)).elim)).trans (by
    change F ((single i (1 : Aᵐᵒᵖ) : Fin r → _) i • _) i 1 = _; rw [single_eq_same, one_smul]
    exact (p1_g (fun z : Fin r → Dual k A => z i 1) (F.hom.hom.map_smul _ m)).trans (p1_g (F m i) (mul_one x)))))
 have ri : RightInverse v t := fun l => p1_e fun g => by
  change (∑ i, l (f i (p1_r (1 : A) • g (single i 1)))) = l g
  have h1 : (∑ i, l (f i (p1_r (1 : A) • g (single i 1)))) = ∑ i, l (f i (g (single i 1))) :=
   p1_4 rfl fun i _ => p1_g (fun z => l (f i z)) (one_smul Aᵐᵒᵖ _)
  exact h1.trans ((map_sum l (fun i => f i (g (single i 1))) univ).symm.trans (p1_g l (p1_u (hom_ext (p1_e fun w =>
   (map_sum (mk' (fun q : _ ⟶ M => q.hom w) fun _ _ => rfl) (fun i => f i (g (single i 1))) univ).trans (((p1_4 rfl fun i _ =>
    (g.hom.hom.map_smul _ _).symm).trans (map_sum g.hom.hom _ _).symm).trans (p1_g g.hom (p1_ps w))))))))
 LinearEquiv.ofBijective t ⟨li.injective, ri.surjective⟩
private lemma p1_aj_apply {r : ℕ} (M : p1_M k A) (F : M ⟶ p1_co k A r) (g : p1_fr k A r ⟶ M) :
 p1_aj k M F g = ∑ i, F (g (single i 1)) i 1 := by
 let _ := p1_cm k A; dsimp [p1_aj]; rfl
private lemma p1_aj_comp {r : ℕ} {N M : p1_M k A} (q : N ⟶ M) (F : M ⟶ p1_co k A r)
 (g : p1_fr k A r ⟶ N) : p1_aj k N (q ≫ F) g = p1_aj k M F (g ≫ q) := by
 simp only [p1_aj_apply]; rfl
private def p1_cf (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A] {s r : ℕ}
 (a : Fin s → Fin r → A) : p1_co k A r ⟶ p1_co k A s :=
 letI := p1_cm k A
 p1_m (ofHom ⟨⟨fun u i => ⟨⟨fun x => ∑ j, u j (x * a i j), fun _ _ => by simp [add_mul, sum_add_distrib]⟩,
   fun _ _ => by simp [mul_sum]⟩, fun _ _ => funext fun _ => p1_e fun _ => by dsimp; exact p1_2⟩,
  fun b u => funext fun i => p1_e fun x => by dsimp; exact p1_4 rfl fun j _ => p1_g (u j) (mul_assoc b.unop x (a i j)).symm⟩)
private def p1_tl (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A] {s r : ℕ}
 (a : Fin s → Fin r → A) : p1_fr k A r ⟶ p1_fr k A s :=
 p1_m (ofHom ⟨⟨fun u i => ∑ j, u j * p1_r (a i j),
  fun _ _ => funext fun _ => by simp [add_mul, sum_add_distrib]⟩, fun _ _ => funext fun _ => by simp [mul_assoc, mul_sum]⟩)
private lemma p1_ac {s r : ℕ} (a : Fin s → Fin r → A) (M : p1_M k A) (F : M ⟶ p1_co k A r)
 (g : p1_fr k A s ⟶ M) : p1_aj k M (F ≫ p1_cf k a) g = p1_aj k M F (p1_tl k a ≫ g) := by
 let _ := p1_cm k A
 have l : p1_aj k M (F ≫ p1_cf k a) g = ∑ i, ∑ j, F (g (single i 1)) j (1 * a i j) := by
  rw [p1_aj_apply]; rfl
 have d : p1_aj k M F (p1_tl k a ≫ g) = ∑ j, F (g ((p1_tl k a).hom (single j 1))) j 1 := by
  rw [p1_aj_apply]; rfl
 rw [l, d]
 refine ((p1_4 rfl fun i _ => p1_4 rfl fun j _ =>
  (p1_g (F (g (single i 1)) j) ((one_mul _).trans (mul_one _).symm)).trans
   (p1_g (fun z : Fin r → Dual k A => z j 1) (F.hom.hom.map_smul (p1_r (a i j)) (g (single i 1)))).symm).trans
  Finset.sum_comm).trans (p1_4 rfl fun j _ => ?_).symm
 have w : (p1_tl k a).hom (single j 1) = ∑ i, p1_r (a i j) • (single i 1 : Fin s → Aᵐᵒᵖ) :=
  funext fun _ => by rw [sum_apply]; change (∑ l, (single j (1 : Aᵐᵒᵖ) : Fin r → _) l * _) = _; simp [single_apply]
 exact (p1_g (fun z : Fin r → Dual k A => z j 1) ((p1_g (F.hom ∘ g.hom) w).trans (((p1_g F.hom.hom (map_sum g.hom.hom _ _)).trans
  (map_sum F.hom.hom _ _)).trans (p1_4 rfl fun i _ => p1_g F.hom.hom (g.hom.hom.map_smul _ _))))).trans
  (map_sum (mk' (fun z : Fin r → Dual k A => z j 1) fun _ _ => rfl) _ _)
private lemma p1_cp (Z : p1_M k A) : ∃ (r s : ℕ) (j : Z ⟶ p1_co k A r) (a : Fin s → Fin r → A)
 (h : j.hom ≫ (p1_cf k a).hom = 0), Mono j.hom ∧ (mk j.hom (p1_cf k a).hom h).Exact := by
 let _ := p1_km k Z.obj; have _ : Module.Finite k Z.obj := Z.2; let _ := p1_cm k A
 let b := finBasis k (Dual k Z.obj); let r := finrank k (Dual k Z.obj)
 let q : (Fin r → A) →ₗ[k] Dual k Z.obj := ⟨⟨fun v => ⟨⟨fun m => ∑ i, b i (p1_r (v i) • m),
  fun _ _ => by simp [smul_add, sum_add_distrib]⟩, fun c m => by dsimp; exact (p1_4 rfl fun i _ =>
   (p1_g (b i) ((mul_smul (p1_r (v i)) (algebraMap k Aᵐᵒᵖ c) m).symm.trans ((p1_g (· • m) (commutes c (p1_r (v i))).symm).trans (mul_smul (algebraMap k Aᵐᵒᵖ c) _ m)))).trans ((b i).map_smul c _)).trans (mul_sum _ _ _).symm⟩,
  fun _ _ => p1_e fun _ => by simp [MulOpposite.op_add, add_smul, sum_add_distrib]⟩,
  fun c v => p1_e fun m => by dsimp; exact (p1_4 rfl fun i _ => (p1_g (b i) (p1_os c (v i) m)).trans ((b i).map_smul c _)).trans (mul_sum _ _ c).symm⟩
 let d := finBasis k (ker q); let a : Fin _ → Fin r → A := fun i l => (d i).1 l
 refine ⟨r, _, p1_m (p1_cl b), a, ModuleCat.hom_ext (p1_e fun m => funext fun i => p1_e fun x =>
  show (∑ l, b l (p1_r (x * a i l) • m)) = 0 from
   (p1_4 rfl fun l _ => p1_g (b l) (mul_smul (p1_r (a i l)) (p1_r x) m)).trans (DFunLike.congr_fun (d i).2 (p1_r x • m))),
  p1_lk _ fun m h => (evalEquiv k Z.obj).injective (b.ext fun i =>
   show b i m = b i 0 from
    ((p1_g (b i) (one_smul Aᵐᵒᵖ m).symm).trans (show b i ((1 : Aᵐᵒᵖ) • m) = 0 from p1_g (fun u : Fin r → Dual k A => u i 1) h)).trans (p1_0 (b i)).symm),
  (p1_x _).mpr fun u h => ?_⟩
 obtain ⟨w, e⟩ := p1_qf q ⟨⟨fun v => ∑ l, u l (v l), fun _ _ => (p1_4 rfl fun l _ => (u l).map_add _ _).trans p1_2⟩, fun _ _ => by simp [mul_sum]⟩ fun v hv => by
  change (∑ l, u l (v l)) = 0
  have hv' : v = ∑ i, d.repr ⟨v, hv⟩ i • (d i).1 :=
   ((map_sum (ker q).subtype (fun i => d.repr ⟨v, hv⟩ i • d i) univ).symm.trans
    (p1_g Subtype.val (d.sum_repr ⟨v, hv⟩))).symm
  rw [hv']
  simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_comm.trans (sum_eq_zero fun i _ => ?_)
  have z : (∑ l, u l ((d i).1 l)) = 0 := by
   have z0 : (∑ l, u l (1 * a i l)) = 0 := p1_g (fun w : Fin _ → Dual k A => w i 1) h
   simpa only [one_mul] using z0
  rw [← mul_sum, z, mul_zero]
 exact ⟨(evalEquiv k Z.obj).symm w, funext fun l => p1_e fun x => by
  let z0 : Z.obj := (evalEquiv k Z.obj).symm w
  have h1 : q (single l x) z0 = b l (p1_r x • z0) :=
   (sum_eq_single l (fun i _ hi => by change b i (p1_r ((single l x : Fin r → A) i) • z0) = 0; rw [single_eq_of_ne' hi.symm, show p1_r (0 : A) = 0 from rfl, zero_smul, p1_0]) fun hm => (hm (mem_univ l)).elim).trans
    (by rw [single_eq_same])
  have h2 : w (q (single l x)) = q (single l x) z0 :=
   (DFunLike.congr_fun ((evalEquiv k Z.obj).apply_symm_apply w) (q (single l x))).symm
  have h3 : (∑ i, u i ((single l x : Fin r → A) i)) = u l x :=
   (sum_eq_single l (fun i _ hi => by rw [single_eq_of_ne' hi.symm, p1_0]) fun hm => (hm (mem_univ l)).elim).trans (by rw [single_eq_same])
  exact show b l (p1_r x • z0) = u l x from h1.symm.trans (h2.symm.trans ((e (single l x)).trans h3))⟩
private lemma p1_hl (M : p1_M k A) :
 ∃ (E C : p1_M k A) (j : M ⟶ E) (q : E ⟶ C), IsInjectiveHullSeq j.hom q.hom := by
 let c := fun d => ∃ (E : p1_M k A) (j : M ⟶ E), Injective E.obj ∧ Mono j.hom ∧ kFinrank k E.obj = d
 have x : ∃ d, c d := let ⟨r, _, j, _, _, h, _⟩ := p1_cp M; ⟨_, _, j, p1_ci r, h, rfl⟩
 let _ := Classical.decPred c; obtain ⟨E, j, hE, hj, d⟩ := find_spec x
 refine ⟨E, p1_fc j, j, p1_m (π j.hom), hE, p1_O _, p1_se (p1_cx _) hj inferInstance, fun _ v hv => ?_⟩
 let p : E.obj ⟶ of Aᵐᵒᵖ (E.obj ⧸ ker v.hom) := ofHom (ker v.hom).mkQ
 have _ := p1_lk (j.hom ≫ p) fun m h => (p1_i (j.hom ≫ v)).mp hv
  (((Submodule.Quotient.mk_eq_zero _).mp h : v (j m) = 0).trans (p1_0 (j.hom ≫ v).hom).symm)
 let s := factorThru j.hom (j.hom ≫ p); let e := p ≫ s
 have w : ∀ m y, (e.hom ^ m) (j y) = j y := fun m => Nat.rec (fun _ => rfl) (fun m i y => by
  rw [pow_succ]; exact (p1_g (e.hom ^ m) (p1_c (comp_factorThru j.hom (j.hom ≫ p)) y)).trans (i y)) m
 obtain ⟨m, i, _⟩ := p1_fs e fun n R r q t rq ht => d.symm ▸ find_min' x ⟨R, p1_m (j.hom ≫ t), p1_ir hE r q rq,
  (p1_i _).mpr fun a b h => (p1_i j.hom).mp hj ((w n a).symm.trans ((ht _).symm.trans ((p1_g r h).trans ((ht _).trans (w n b))))), rfl⟩
 exact p1_lk v fun y h => i (by change (e.hom ^ m) (s (Submodule.Quotient.mk y)) = (e.hom ^ (m + 1)) 0; rw [(Submodule.Quotient.mk_eq_zero _).mpr h, p1_0, p1_0, p1_0])
private def p1_ds (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (W M : p1_M k A) :
 Submodule k (p1_L k (Y := k) (p1_hk k W M) inferInstance) :=
 letI := p1_hk k W M
 ⟨⟨⟨{l | ∀ h : W ⟶ M, p1_p h.hom → l h = 0}, fun {x y} a b h p => by change x h + y h = 0; rw [a h p, b h p, add_zero]⟩,
  fun _ _ => rfl⟩, fun c {x} a h p => by change c * x h = 0; rw [a h p, mul_zero]⟩
omit [Module.Finite k A] in
private lemma p1_de {W M : p1_M k A} {a b : p1_ds k W M} (h : ∀ f, a.1 f = b.1 f) : a = b :=
 let _ := p1_hk k W M; Subtype.ext (p1_e h)
private def p1_dh (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (W : p1_M k A) : p1_C k A where
 obj M := .of (p1_ds k W M.unop)
 map {M N} f := letI := p1_hk k W M.unop; letI := p1_hk k W N.unop
  p1_a (mk' (fun l => ⟨⟨⟨fun h => l.1 (h ≫ f.unop), fun x y => (p1_g l.1 (add_comp _ _ _ x y f.unop)).trans (p1_3 l.1 _ _)⟩,
   fun c h => (p1_g l.1 (assoc (p1_sr k W c) h f.unop)).trans (l.1.map_smul c _)⟩,
   fun _ ⟨Q, p, a, b, e⟩ => l.2 _ ⟨Q, p, a, b ≫ f.unop.hom, by simp [← e]⟩⟩) fun _ _ => p1_de fun _ => rfl)
 map_id _ := by ext l : 2; exact p1_de fun h => p1_g l.1 (comp_id h)
 map_comp _ _ := by ext l : 2; exact p1_de fun _ => p1_g l.1 (assoc _ _ _).symm
private def p1_pk (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] {U V : p1_M k A}
 (t : U ⟶ V) (M : p1_M k A) : p1_L k (p1_hk k V M) (p1_hk k U M) :=
 letI := p1_hk k V M; letI := p1_hk k U M
 ⟨⟨(t ≫ ·), fun _ _ => comp_add _ _ _ _ _ _⟩, fun c h => by
  change t ≫ p1_sr k V c ≫ h = p1_sr k U c ≫ t ≫ h; rw [← assoc, ← p1_sc, assoc]⟩
private lemma p1_ah {s r : ℕ} (a : Fin s → Fin r → A) {C : p1_M k A} (p : p1_co k A r ⟶ C)
 (hp : Epi p.hom) (i : C ⟶ p1_co k A s) (pi : p ≫ i = p1_cf k a) :
 ∃ b : p1_y.obj C ⟶ p1_dh k (p1_fc (p1_tl k a)), ∀ M f h,
  (b.app (op M) f).1 h = p1_aj k M (f ≫ i) (p1_m (π (p1_tl k a).hom) ≫ h) :=
 let t := p1_tl k a; let w : p1_fr k A s ⟶ p1_fc t := p1_m (π t.hom)
 ⟨{ app M := letI := p1_hk k (p1_fr k A s) M.unop; letI := p1_hk k (p1_fc t) M.unop
     p1_a (mk' (fun f : M.unop ⟶ C =>
      ⟨(p1_aj k M.unop (f ≫ i)).comp (p1_pk k w M.unop), fun h d => by
       obtain ⟨n, q, hq⟩ := p1_fe M.unop; obtain ⟨v, hv⟩ := (p1_pf (p1_fp n) q.hom hq h.hom).mp d
       have _ : Projective (p1_fr k A n).obj := p1_fp n
       let u : p1_fr k A n ⟶ p1_co k A r := p1_m (Projective.factorThru (q ≫ f).hom p.hom)
       let _ := p1_hk k (p1_fr k A r) (p1_fr k A n)
       change p1_aj k M.unop (f ≫ i) (w ≫ h) = 0
       rw [show h = p1_m v ≫ q from p1_u hv.symm, ← assoc w, ← p1_aj_comp q (f ≫ i) (w ≫ p1_m v)]
       rw [show q ≫ f ≫ i = u ≫ p1_cf k a by rw [← pi, ← assoc]; exact p1_u ((p1_g (· ≫ i.hom) (Projective.factorThru_comp (q ≫ f).hom p.hom)).symm.trans (assoc _ _ _)), p1_ac]
       change p1_aj k _ u (t ≫ w ≫ p1_m v) = 0; rw [← assoc, show t ≫ w = 0 from p1_u (p1_O _), zero_comp]; exact p1_0 _⟩)
      fun x y => p1_de fun _ => DFunLike.congr_fun ((p1_g (p1_aj k M.unop) (add_comp _ _ _ x y i)).trans (p1_3 (p1_aj k M.unop) _ _)) _)
    naturality {M N} g := by
     ext f : 2; refine p1_de fun h => ?_
     let f' : M.unop ⟶ C := f
     exact ((p1_g (p1_aj k N.unop · (w ≫ h)) (assoc g.unop f' i)).trans
      ((p1_aj_comp g.unop (f' ≫ i) (w ≫ h)).trans (p1_g (p1_aj k M.unop (f' ≫ i)) (assoc w h g.unop))) :
       p1_aj k N.unop ((g.unop ≫ f') ≫ i) (w ≫ h) = p1_aj k M.unop (f' ≫ i) (w ≫ (h ≫ g.unop))) },
  fun _ _ _ => rfl⟩
private lemma p1_ar {s r : ℕ} (a : Fin s → Fin r → A) {Z : p1_M k A} (j : Z ⟶ p1_co k A r)
 (hj : j.hom ≫ (p1_cf k a).hom = 0) (jm : Mono j.hom) (jx : (mk j.hom (p1_cf k a).hom hj).Exact) :
 ∃ c : IsStableCoherent k A (p1_dh k (p1_fc (p1_tl k a))), IsExt1Functor Z ⟨_, c⟩ := by
 let t := p1_tl k a; let W := p1_fc t; let w : p1_fr k A s ⟶ W := p1_m (π t.hom)
 let p : p1_co k A r ⟶ p1_fc j := p1_m (π j.hom); have pe : Epi p.hom := inferInstance
 let i : p1_fc j ⟶ p1_co k A s := p1_m (cokernel.desc j.hom (p1_cf k a).hom hj)
 have pi : p ≫ i = p1_cf k a := p1_u (π_desc _ _ _)
 have im := p1_lk i.hom fun y h => by
  obtain ⟨x, rfl⟩ := (p1_s p.hom).mp pe y
  obtain ⟨z, rfl⟩ := (p1_x _).mp jx x ((p1_c (p1_h pi) x).symm.trans h); exact p1_c (p1_O j.hom) z
 have ak : ∀ M (f : M ⟶ p1_co k A s), (∀ h : W ⟶ M, p1_aj k M f (w ≫ h) = 0) → ∃ u, u ≫ p1_cf k a = f :=
  fun M f h => let _ := p1_hk k (p1_fr k A s) M; let _ := p1_hk k (p1_fr k A r) M
   let ⟨u, e⟩ := p1_qf (p1_pk k t M) (p1_aj k M f) fun g c =>
    (p1_u (π_desc _ _ _) : w ≫ p1_m (cokernel.desc t.hom g.hom (p1_h c)) = g) ▸ h _
   ⟨(p1_aj k M).symm u, (p1_aj k M).injective (p1_e fun g => (p1_ac a M _ g).trans (by rw [(p1_aj k M).apply_symm_apply]; exact e g))⟩
 obtain ⟨b, ba⟩ := p1_ah a p pe i pi
 have hs : ∀ M, Surjective (b.app (op M)) := fun M l => by
  let _ := p1_hk k (p1_fr k A s) M; let _ := p1_hk k W M
  obtain ⟨d, hd⟩ := p1_lv (p1_pk k w M) fun _ _ h => p1_u ((p1_7 w.hom).mp (p1_h h))
  let g := (p1_aj k M).symm (l.1.comp d); obtain ⟨n, q, hq⟩ := p1_fe M
  have hg : ∀ h, p1_aj k M g (w ≫ h) = l.1 h := fun h => by rw [(p1_aj k M).apply_symm_apply]; exact p1_g l.1 (hd h)
  obtain ⟨u, hu⟩ := ak _ (q ≫ g) fun v => (p1_aj_comp q g (w ≫ v)).trans ((p1_g (p1_aj k M g) (assoc w v q)).trans ((hg (v ≫ q)).trans (l.2 _ ⟨_, p1_fp n, v.hom, q.hom, rfl⟩)))
  obtain ⟨f, hf⟩ := p1_ml i im g fun m => let ⟨v, e⟩ := (p1_s q.hom).mp hq m
   ⟨p (u v), (p1_c (p1_h pi) _).trans ((p1_c (p1_h hu) v).trans (p1_g g e))⟩
  exact ⟨f, p1_de fun h => (ba M f h).trans (hf.symm ▸ hg h)⟩
 have hk : ∀ M f, b.app (op M) f = 0 ↔ ∃ u, u ≫ p = f := fun M f =>
  ⟨fun h => let ⟨u, e⟩ := ak M (f ≫ i) fun c => (ba M f c).symm.trans (p1_g (fun z : p1_ds k W M => z.1 c) h)
   ⟨u, p1_u ((p1_6 i.hom).mp ((assoc _ _ _).trans ((p1_g _ (p1_h pi)).trans (p1_h e))))⟩,
   fun ⟨u, e⟩ => e ▸ p1_de fun h => (ba M _ h).trans (by
    let _ := p1_hk k (p1_fr k A r) M
    rw [assoc, pi, p1_ac, ← assoc t, show t ≫ w = 0 from p1_u (p1_O _), zero_comp]; exact p1_0 _)⟩
 have hb : p1_y.map p ≫ b = 0 := by ext M u; exact (hk M.unop _).mpr ⟨u, rfl⟩
 exact ⟨⟨p1_mc p b hs hk, fun P c => (p1_za _).mpr fun l => p1_de fun h => l.2 h ⟨_, c, h.hom, 𝟙 _, comp_id _⟩⟩,
  _, _, j, p, p1_O _, b, hb, p1_ci r, p1_se (p1_cx _) jm pe, (p1_ne b).mpr hs, (p1_nx _ _ hb).mpr fun M f => (hk M f).mp⟩
private def p1_yd {W : p1_M k A} (F : p1_S k A) (a : F.obj.Additive) (c : IsStableCoherent k A (p1_dh k W))
 (u : p1_L k (Y := k) (@p1_fk2 k A _ _ _ F.obj a W) inferInstance) : F ⟶ ⟨p1_dh k W, c⟩ :=
 haveI := a; letI := p1_fk2 k F.obj W
 p1_m { app M := letI := p1_hk k W M.unop
         p1_a (mk' (fun y => ⟨⟨⟨fun h => u (F.obj.map h.op y),
          fun x z => by rw [show (x + z).op = x.op + z.op from rfl, Functor.map_add]; exact p1_3 u _ _⟩,
          fun s h => by change u (F.obj.map (p1_sr k W s ≫ h).op y) = _; rw [op_comp, F.obj.map_comp]; exact u.map_smul s _⟩,
          fun h p => (p1_g u (p1_sv F y h p)).trans (p1_0 u)⟩)
          fun x z => p1_de fun h => (p1_g u (p1_3 (F.obj.map h.op).hom x z)).trans (p1_3 u _ _))
        naturality _ _ f := by ext y : 2; exact p1_de fun h => p1_g u (p1_c (F.obj.map_comp f h.op).symm y) }
private lemma p1_di (W : p1_M k A) (s : IsStableCoherent k A (p1_dh k W)) :
 Injective (⟨p1_dh k W, s⟩ : p1_S k A) := ⟨fun {F G} f a ha => by
 have _ := F.2.1.1; have _ := G.2.1.1; let _ := p1_fk2 k F.obj W; let _ := p1_fk2 k G.obj W; let _ := p1_hk k W W
 obtain ⟨r, hr⟩ := p1_lv (p1_ak k a.hom W) ((p1_nm a.hom).mp ((p1_tm a).mp ha) W)
 let e : F.obj.obj (op W) →ₗ[k] k := ⟨⟨fun x => (f.hom.app (op W) x).1 (𝟙 W),
  fun _ _ => by rw [p1_3 (f.hom.app _).hom]; rfl⟩, fun c x => by
   change (f.hom.app _ (F.obj.map (p1_sr k W c).op x)).1 (𝟙 W) = _; rw [p1_nn f.hom _ x]
   exact (p1_g (f.hom.app _ x).1 ((id_comp _).trans (comp_id _).symm)).trans ((f.hom.app _ x).1.map_smul c _)⟩
 refine ⟨p1_yd G G.2.1.1 s (e.comp r), ?_⟩; ext M x; refine p1_de fun h => ?_
 change e (r (G.obj.map h.op (a.hom.app _ x))) = _; rw [← p1_nn a.hom h x]
 exact (p1_g e (hr _)).trans ((p1_g (fun z : p1_ds k W W => z.1 (𝟙 W)) (p1_nn f.hom h x)).trans (p1_g (f.hom.app _ x).1 (id_comp h)))⟩
private lemma p1_xe (Z : p1_M k A) : ∃ E : p1_S k A, IsExt1Functor Z E ∧ Injective E :=
 let ⟨_, _, j, a, h, m, x⟩ := p1_cp Z; let ⟨s, e⟩ := p1_ar a j h m x; ⟨⟨_, s⟩, e, p1_di _ s⟩
private lemma p1_ei (F : p1_S k A) :
 ∃ (Z : p1_M k A) (E : p1_S k A) (i : F ⟶ E), Injective E ∧ IsExt1Functor Z E ∧ Mono i := by
 let jk : ∀ {Y Z} (M : p1_M k A) (j : Y ⟶ Z), p1_L k (p1_hk k M Y) (p1_hk k M Z) :=
  fun {Y Z} M j => letI := p1_hk k M Y; letI := p1_hk k M Z; ⟨⟨(· ≫ j), fun _ _ => add_comp _ _ _ _ _ _⟩, fun _ _ => assoc _ _ _⟩
 let al : ∀ {r} (M : p1_M k A) (h : p1_fr k A r ⟶ M), p1_L k (Y := k) (p1_hk k M (p1_co k A r)) inferInstance :=
  fun {r} M h => letI := p1_hk k M (p1_co k A r); letI := p1_hk k (p1_fr k A r) M; ⟨⟨(p1_aj k M · h), fun _ _ => by rw [p1_3]; rfl⟩, fun s G => DFunLike.congr_fun ((p1_aj k M).map_smul s G) h⟩
 have as : ∀ {r} (M : p1_M k A) (v : p1_L k (Y := k) (p1_hk k M (p1_co k A r)) inferInstance), ∃ h, ∀ G, p1_aj k M G h = v G :=
  fun {r} M v => let _ := p1_hk k (p1_fr k A r) M; let _ := p1_hk k M (p1_co k A r); have _ := p1_hf k (p1_fr k A r) M
   ⟨(evalEquiv k _).symm (v.comp (p1_aj k M).symm.toLinearMap), fun G =>
    (DFunLike.congr_fun ((evalEquiv k _).apply_symm_apply _) (p1_aj k M G)).trans (p1_g v ((p1_aj k M).symm_apply_apply G))⟩
 have hs : ∀ {Y r} (j : Y ⟶ p1_co k A r), Mono j.hom → ∀ M (u : p1_L k (Y := k) (p1_hk k M Y) inferInstance),
  ∃ h, ∀ g, p1_aj k M (g ≫ j) h = u g := fun {Y r} j _ M u => by
  let _ := p1_hk k M Y; let _ := p1_hk k M (p1_co k A r)
  obtain ⟨d, hd⟩ := p1_lv (jk M j) fun _ _ h => p1_u ((p1_6 j.hom).mp (p1_h h))
  obtain ⟨h, e⟩ := as M (u.comp d); exact ⟨h, fun g => (e _).trans (p1_g u (hd g))⟩
 have _ := F.2.1.1; obtain ⟨Y, X, u, q, sq, kq⟩ := p1_uc F.2.1
 obtain ⟨r, _, j0, _, _, m0, _⟩ := p1_cp X; obtain ⟨s0, s1, j1, b, jb, m1, x1⟩ := p1_cp Y
 let _ := p1_hk k (p1_fr k A r) Y; let _ := p1_hk k (p1_fr k A r) (p1_co k A r)
 obtain ⟨c, hc⟩ := hs j1 m1 _ ((al _ (𝟙 _)).comp (jk _ (u ≫ j0)))
 let F0 := p1_fr k A r
 have cn : ∀ M (h : F0 ⟶ M) t, p1_aj k M (t ≫ j1) (c ≫ h) = p1_aj k M (t ≫ u ≫ j0) h :=
  fun _ h t => (p1_aj_comp h (t ≫ j1) c).symm.trans ((p1_g (p1_aj k F0 · c) (assoc h t j1).symm).trans
   ((hc (h ≫ t)).trans (by
    change p1_aj k F0 ((h ≫ t) ≫ u ≫ j0) (𝟙 F0) = _
    rw [assoc, p1_aj_comp]
    exact p1_g (p1_aj k _ (t ≫ u ≫ j0)) (id_comp h))))
 let e := finSumFinEquiv (m := s1) (n := r)
 let a : Fin (s1 + r) → Fin s0 → A := fun i l => (e.symm i).casesOn (b · l) fun j => -(c.hom (single l 1) j).unop
 let iL : p1_fr k A s1 ⟶ p1_fr k A (s1 + r) := p1_tl k fun i x => if e (.inl x) = i then 1 else 0
 let iR : p1_fr k A r ⟶ p1_fr k A (s1 + r) := p1_tl k fun i j => if e (.inr j) = i then 1 else 0
 have it : ∀ {n} (u : Fin n → Aᵐᵒᵖ) (f : Fin n → Fin (s1 + r)) i,
  (p1_tl k fun i x => if f x = i then (1 : A) else 0).hom u i = ∑ x, if f x = i then u x else 0 :=
  fun u f i => show (∑ x, u x * p1_r (if f x = i then 1 else 0)) = _ from p1_4 rfl fun x _ => by by_cases h : f x = i <;> simp [h, MulOpposite.op_one, MulOpposite.op_zero]
 have ea : p1_tl k a = p1_tl k b ≫ iL - c ≫ iR := p1_u (hom_ext (p1_e fun v => funext fun i => by
  change (∑ l, v l * p1_r (a i l)) = (iL.hom ((p1_tl k b).hom v) i) - (iR.hom (c.hom v) i)
  have hIL : iL.hom ((p1_tl k b).hom v) i = ∑ x, if Sum.inl x = e.symm i then (p1_tl k b).hom v x else 0 :=
   (it _ (fun x => e (.inl x)) i).trans (p1_4 rfl fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl)
  have hIR : iR.hom (c.hom v) i = ∑ j, if Sum.inr j = e.symm i then c.hom v j else 0 :=
   (it _ (fun j => e (.inr j)) i).trans (p1_4 rfl fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl)
  rw [hIL, hIR]; dsimp only [a]; cases e.symm i with
  | inl x =>
   have hsL : (∑ x0 : Fin s1, if (Sum.inl x0 : Fin s1 ⊕ Fin r) = Sum.inl x then (p1_tl k b).hom v x0 else 0) = (p1_tl k b).hom v x :=
    (sum_eq_single x (fun x0 _ h => if_neg fun hx => h (Sum.inl.inj hx)) fun h => (h (mem_univ x)).elim).trans (if_pos rfl)
   have hsR : (∑ j0 : Fin r, if (Sum.inr j0 : Fin s1 ⊕ Fin r) = Sum.inl x then c.hom v j0 else 0) = 0 :=
    sum_eq_zero fun j0 _ => if_neg Sum.inr_ne_inl
   rw [hsL, hsR, sub_zero]; rfl
  | inr j =>
   have hsL : (∑ x0 : Fin s1, if (Sum.inl x0 : Fin s1 ⊕ Fin r) = Sum.inr j then (p1_tl k b).hom v x0 else 0) = 0 :=
    sum_eq_zero fun x0 _ => if_neg Sum.inl_ne_inr
   have hsR : (∑ j0 : Fin r, if (Sum.inr j0 : Fin s1 ⊕ Fin r) = Sum.inr j then c.hom v j0 else 0) = c.hom v j :=
    (sum_eq_single j (fun j0 _ h => if_neg fun hj => h (Sum.inr.inj hj)) fun h => (h (mem_univ j)).elim).trans (if_pos rfl)
   rw [hsL, hsR, zero_sub]
   have hn : (∑ l, v l * p1_r (-(c.hom (single l 1) j).unop)) = -(∑ l, v l * c.hom (single l 1) j) :=
    (p1_4 rfl fun l _ => mul_neg (v l) (c.hom (single l 1) j)).trans (sum_neg_distrib _)
   exact hn.trans (p1_g (-·) ((sum_apply j univ fun l => v l • c.hom (single l 1)).symm.trans (congrFun (((p1_4 rfl fun _ _ =>
    (c.hom.hom.map_smul _ _).symm).trans (map_sum c.hom.hom _ _).symm).trans (p1_g c.hom (p1_ps v))) j)))))
 obtain ⟨sc, ex⟩ := p1_ar a (p1_m (ι (p1_cf k a).hom) : p1_fk (p1_cf k a) ⟶ _) (p1_R _) inferInstance (p1_kx _)
 let W := p1_fc (p1_tl k a); let w : p1_fr k A (s1 + r) ⟶ W := p1_m (π (p1_tl k a).hom)
 have cm : p1_tl k b ≫ iL ≫ w = c ≫ iR ≫ w := p1_8.mp (by simpa [ea, sub_comp, assoc] using (p1_u (p1_O _) : p1_tl k a ≫ w = 0))
 let _ := p1_fk2 k (p1_y.obj X) W; let _ := p1_fk2 k F.obj W; let _ := p1_hk k W (p1_co k A r)
 obtain ⟨m, hm⟩ := p1_qf (p1_ak k q W) ((al W (iR ≫ w)).comp (jk W j0)) fun g hg => by
  obtain ⟨t, rfl⟩ := (kq W g).mp hg; change p1_aj k W ((t ≫ u) ≫ j0) (iR ≫ w) = 0
  rw [assoc, ← cn, ← cm, ← p1_ac, show (t ≫ j1) ≫ p1_cf k b = 0 from p1_u (by simp [jb]), p1_aj_apply]
  exact sum_eq_zero fun _ _ => rfl
 let f := p1_yd F inferInstance sc m
 refine ⟨_, _, f, p1_di W sc, ex, (p1_tm f).mpr (p1_mz f.hom fun M x hx => by_contra fun x0 => ?_)⟩
 let _ := p1_fk2 k (p1_y.obj X) M; let _ := p1_fk2 k F.obj M; obtain ⟨l, hl⟩ := p1_dn (k := k) x0
 obtain ⟨h, hh⟩ := hs j0 m0 M (l.comp (p1_ak k q M))
 let _ := p1_hk k M (p1_co k A s0); let _ := p1_hk k M (p1_co k A s1)
 obtain ⟨v, hv⟩ := p1_qf (jk M (p1_cf k b)) (al M (c ≫ h)) fun G hG => by
  obtain ⟨t, rfl⟩ := p1_ml j1 m1 G fun y => (p1_x _).mp x1 (G y) (p1_c (p1_h hG) y)
  change p1_aj k M (t ≫ j1) (c ≫ h) = 0; rw [cn, ← assoc, hh]; exact (p1_g l ((kq M _).mpr ⟨t, rfl⟩)).trans (p1_0 l)
 obtain ⟨z, hz⟩ := as M v
 have bz : p1_tl k b ≫ z = c ≫ h := let _ := p1_hk k (p1_fr k A s0) M; have _ := p1_hf k (p1_fr k A s0) M
  (evalEquiv k _).injective (p1_e fun d => let ⟨G, o⟩ := (p1_aj k M).surjective d
   o ▸ (p1_ac b M G z).symm.trans ((hz (G ≫ p1_cf k b)).trans (hv G)))
 let pL : p1_fr k A (s1 + r) ⟶ p1_fr k A s1 :=
  p1_m (ofHom ⟨⟨fun d i => d (e (.inl i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
 let pR : p1_fr k A (s1 + r) ⟶ p1_fr k A r :=
  p1_m (ofHom ⟨⟨fun d j => d (e (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
 let p : p1_fr k A (s1 + r) ⟶ M := pL ≫ z + pR ≫ h
 have eL : iL ≫ p = z := p1_u (hom_ext (p1_e fun d => by
  change z.hom (fun x => iL.hom d (e (.inl x))) + h.hom (fun j => iL.hom d (e (.inr j))) = z.hom d
  have f1 : (fun x => iL.hom d (e (.inl x))) = d := funext fun x =>
   (it d (fun x0 => e (.inl x0)) (e (.inl x))).trans
    ((sum_eq_single x (fun x0 _ hne => if_neg fun he => hne (Sum.inl.inj (e.injective he))) fun hm => (hm (mem_univ x)).elim).trans (if_pos rfl))
  have f2 : (fun j => iL.hom d (e (.inr j))) = 0 := funext fun j =>
   (it d (fun x0 => e (.inl x0)) (e (.inr j))).trans (sum_eq_zero fun x0 _ => if_neg fun he => Sum.inl_ne_inr (e.injective he))
  rw [f1, f2]; exact (p1_g (z d + ·) (p1_0 h.hom.hom)).trans (add_zero _)))
 have eR : iR ≫ p = h := p1_u (hom_ext (p1_e fun d => by
  change z.hom (fun x => iR.hom d (e (.inl x))) + h.hom (fun j => iR.hom d (e (.inr j))) = h.hom d
  have f1 : (fun x => iR.hom d (e (.inl x))) = 0 := funext fun x =>
   (it d (fun j0 => e (.inr j0)) (e (.inl x))).trans (sum_eq_zero fun j0 _ => if_neg fun he => Sum.inr_ne_inl (e.injective he))
  have f2 : (fun j => iR.hom d (e (.inr j))) = d := funext fun j =>
   (it d (fun j0 => e (.inr j0)) (e (.inr j))).trans
    ((sum_eq_single j (fun j0 _ hne => if_neg fun he => hne (Sum.inr.inj (e.injective he))) fun hm => (hm (mem_univ j)).elim).trans (if_pos rfl))
  rw [f1, f2]; exact (p1_g (· + h d) (p1_0 z.hom.hom)).trans (zero_add _)))
 let o : W ⟶ M := p1_m (cokernel.desc _ p.hom (p1_h (show p1_tl k a ≫ p = 0 by rw [ea, sub_comp, assoc, eL, assoc, eR, bz, sub_self])))
 have ir : (iR ≫ w) ≫ o = h := (assoc iR w o).trans ((p1_g (iR ≫ ·) (p1_u (π_desc _ _ _))).trans eR)
 obtain ⟨g1, rfl⟩ := sq M x; let g : M ⟶ X := g1
 exact one_ne_zero (hl.symm.trans ((hh g).symm.trans (by
  rw [← ir, ← p1_aj_comp o (g ≫ j0) (iR ≫ w), ← assoc o g]
  exact (hm (o ≫ g)).symm.trans ((p1_g m (p1_nn q o g)).trans (p1_g (fun d : p1_ds k W M => d.1 o) hx)))))
end
private structure p1_er (Z : p1_M k A) (E : p1_S k A) where
 (I C : p1_M k A) (j : Z ⟶ I) (p : I ⟶ C) (jp : j.hom ≫ p.hom = 0) (b : p1_y.obj C ⟶ E.obj)
 (hb : p1_y.map p ≫ b = 0) (ij : Injective I.obj) (se : (mk j.hom p.hom jp).ShortExact)
 (ep : Epi b) (ex : (mk (p1_y.map p) b hb).Exact)
private lemma p1_eo {Z : p1_M k A} {E : p1_S k A} (h : IsExt1Functor Z E) : Nonempty (p1_er Z E) :=
 let ⟨I, C, j, p, jp, b, hb, i, s, e, x⟩ := h; ⟨⟨I, C, j, p, jp, b, hb, i, s, e, x⟩⟩
private def p1_em {Z W : p1_M k A} {E F : p1_S k A} (R : p1_er Z E) (T : p1_er W F) (f : Z ⟶ W)
 (a : E ⟶ F) : Prop := ∃ (g : R.I ⟶ T.I) (c : R.C ⟶ T.C),
 R.j ≫ g = f ≫ T.j ∧ R.p ≫ c = g ≫ T.p ∧ R.b ≫ a.hom = p1_y.map c ≫ T.b
private lemma p1_mp {Z W : p1_M k A} {E F : p1_S k A} {R : p1_er Z E} {T : p1_er W F} {f : Z ⟶ W}
 {a : E ⟶ F} (h : p1_em R T f a) : IsExt1Map f a := let ⟨g, c, x, y, w⟩ := h
 ⟨_, _, _, _, _, _, _, _, _, _, g, c, _, _, _, _, R.ij, T.ij, R.se, T.se, x, y, R.ep, R.ex, T.ep, T.ex, w⟩
private lemma p1_sd {X Y Z W : p1_M k A} {f : X ⟶ Y} {g : Y ⟶ Z} {h : f.hom ≫ g.hom = 0}
 (s : (mk f.hom g.hom h).ShortExact) (u : Y ⟶ W) (w : f ≫ u = 0) : ∃ v : Z ⟶ W, g ≫ v = u :=
 p1_ed g s.epi_g u fun _ y => let ⟨x, e⟩ := (p1_x _).mp s.exact _ y; (p1_g u.hom e.symm).trans (p1_c (p1_h w) x)
private lemma p1_sl {X Y Z W : p1_M k A} {f : X ⟶ Y} {g : Y ⟶ Z} {h : f.hom ≫ g.hom = 0}
 (s : (mk f.hom g.hom h).ShortExact) (u : W ⟶ Y) (w : u ≫ g = 0) : ∃ v : W ⟶ X, v ≫ f = u :=
 p1_ml f s.mono_f u fun x => (p1_x _).mp s.exact (u x) (p1_c (p1_h w) x)
private lemma p1_ek {Z W : p1_M k A} {E F : p1_S k A} (R : p1_er Z E) (T : p1_er W F) {f : Z ⟶ W}
 {g : R.I ⟶ T.I} {c : R.C ⟶ T.C} (x : R.j ≫ g = f ≫ T.j) (y : R.p ≫ c = g ≫ T.p) :
 ∃ a : E ⟶ F, p1_em R T f a ∧ R.b ≫ a.hom = p1_y.map c ≫ T.b :=
 let ⟨a, h⟩ := p1_nd R.b R.ep (p1_y.map c ≫ T.b) fun M u e => let ⟨v, d⟩ := (p1_nx _ _ R.hb).mp R.ex M u e
  d ▸ p1_nc (by rw [← assoc, ← p1_y.map_comp, y, p1_y.map_comp, assoc, T.hb, comp_zero]) M v
 ⟨p1_m a, ⟨g, c, x, y, h⟩, h⟩
private lemma p1_eh {Z W : p1_M k A} {E F : p1_S k A} (R : p1_er Z E) (T : p1_er W F) (f : Z ⟶ W) :
 ∃ a : E ⟶ F, p1_em R T f a :=
 have _ := T.ij; have _ := R.se.mono_f
 have x : R.j ≫ p1_m (factorThru (f ≫ T.j).hom R.j.hom) = f ≫ T.j := p1_u (comp_factorThru _ _)
 let ⟨_, y⟩ := p1_sd R.se (_ ≫ T.p) (by rw [← assoc, x]; exact p1_u (by simp [T.jp]))
 ⟨_, (p1_ek R T x y).choose_spec.1⟩
private lemma p1_en {Z W : p1_M k A} {E F : p1_S k A} (R : p1_er Z E) (T : p1_er W F) (a : E ⟶ F) :
 ∃ f : Z ⟶ W, p1_em R T f a := by
 obtain ⟨c, hc⟩ := p1_yl R.b T.b ((p1_ne T.b).mp T.ep R.C) a.hom
 obtain ⟨g, hg⟩ := (p1_nx _ _ T.hb).mp T.ex R.I (R.p ≫ c)
  ((hc _ _).symm.trans ((p1_g (a.hom.app _) (p1_nc R.hb R.I (𝟙 R.I))).trans (p1_0 _)))
 let g1 : R.I ⟶ T.I := g; obtain ⟨f, hf⟩ := p1_sl T.se (R.j ≫ g1) (by rw [assoc, show g1 ≫ T.p = R.p ≫ c from hg, ← assoc, show R.j ≫ R.p = 0 from p1_u R.jp, zero_comp])
 exact ⟨f, g1, c, hf.symm, hg.symm, by ext M u; exact hc M.unop u⟩
private lemma p1_ed2 {Z : p1_M k A} {E : p1_S k A} (R : p1_er Z E) : p1_em R R (𝟙 Z) (𝟙 E) :=
 ⟨𝟙 R.I, 𝟙 R.C, by simp, by simp, by simp⟩
private lemma p1_ec {X Y Z : p1_M k A} {E F G : p1_S k A} {R : p1_er X E} {T : p1_er Y F}
 {U : p1_er Z G} {f : X ⟶ Y} {g : Y ⟶ Z} {a : E ⟶ F} {b : F ⟶ G} (x : p1_em R T f a)
 (y : p1_em T U g b) : p1_em R U (f ≫ g) (a ≫ b) :=
 let ⟨u, c, p, q, r⟩ := x; let ⟨v, d, s, t, w⟩ := y
 ⟨u ≫ v, c ≫ d, by rw [← assoc, p, assoc, s, assoc], by rw [← assoc, q, assoc, t, assoc],
  by change R.b ≫ a.hom ≫ b.hom = _; rw [← assoc, r, assoc, w, ← assoc, ← p1_y.map_comp]⟩
private lemma p1_es {Z W : p1_M k A} {E F : p1_S k A} {R : p1_er Z E} {T : p1_er W F}
 {f g : Z ⟶ W} {a b : E ⟶ F} (x : p1_em R T f a) (y : p1_em R T g b) : p1_em R T (f - g) (a - b) :=
 let ⟨u, c, p, q, r⟩ := x; let ⟨v, d, s, t, w⟩ := y
 ⟨u - v, c - d, by rw [comp_sub, sub_comp, p, s], by rw [comp_sub, sub_comp, q, t],
  by change R.b ≫ (a.hom - b.hom) = _; rw [comp_sub, r, w, ← sub_comp]; rfl⟩
private lemma p1_e0 {Z W : p1_M k A} {E F : p1_S k A} {R : p1_er Z E} {T : p1_er W F} {f : Z ⟶ W}
 {a : E ⟶ F} (h : p1_em R T f a) : a = 0 ↔ p1_J f.hom := by
 obtain ⟨g, c, x, y, w⟩ := h; refine ⟨fun z => ?_, fun ⟨_, _, u, v, e⟩ => ?_⟩
 · have d := (p1_nc w R.C (𝟙 R.C)).symm; rw [z] at d
   obtain ⟨s, hs⟩ := (p1_nx _ _ T.hb).mp T.ex R.C c ((p1_g (T.b.app _) (id_comp c).symm).trans d)
   let s1 : R.C ⟶ T.I := s; obtain ⟨t, ht⟩ := p1_sl T.se (g - R.p ≫ s1) (by rw [sub_comp, assoc, show s1 ≫ T.p = c from hs, y, sub_self])
   have _ := T.se.mono_f; exact ⟨R.I.obj, R.ij, R.j.hom, t.hom, (p1_6 T.j.hom).mp
    (by rw [assoc, show t.hom ≫ T.j.hom = g.hom - R.p.hom ≫ s1.hom from p1_h ht, comp_sub, show R.j.hom ≫ g.hom = f.hom ≫ T.j.hom from p1_h x, ← assoc, R.jp, zero_comp, sub_zero])⟩
 · have _ := R.se.mono_f; have _ := R.se.epi_g; have _ := R.ep
   let t : R.I ⟶ W := p1_m (factorThru u R.j.hom ≫ v)
   obtain ⟨s, hs⟩ := p1_sd R.se (g - t ≫ T.j) (by rw [comp_sub, x, ← assoc, show R.j ≫ t = f from p1_u (by simp [t, ← assoc, e]), sub_self])
   have d : s ≫ T.p = c := p1_u ((p1_7 R.p.hom).mp (p1_h (by rw [← assoc, hs, sub_comp, assoc, show T.j ≫ T.p = 0 from p1_u T.jp, comp_zero, sub_zero, y] : R.p ≫ s ≫ T.p = R.p ≫ c)))
   exact p1_u ((p1_7 R.b).mp (by change R.b ≫ a.hom = R.b ≫ 0; rw [comp_zero, w, ← d, p1_y.map_comp, assoc, T.hb, comp_zero]))
private lemma p1_eu {Z W : p1_M k A} {E F : p1_S k A} {R : p1_er Z E} {T : p1_er W F} {f : Z ⟶ W}
 {a b : E ⟶ F} (x : p1_em R T f a) (y : p1_em R T f b) : a = b :=
 p1_8.mp ((p1_e0 (p1_es x y)).mpr ⟨R.I.obj, R.ij, 0, 0, by simp⟩)
private lemma p1_ee {Z : p1_M k A} {E : p1_S k A} (R : p1_er Z E) :
 ∃ g : End Z →+* End E, Surjective g ∧ ∀ f : End Z, p1_em R R f (g f) :=
 let c : End Z → End E := fun f => (p1_eh R R f).choose
 have h : ∀ f, p1_em R R f (c f) := fun f => (p1_eh R R f).choose_spec
 ⟨{ toFun := c, map_one' := p1_eu (h _) (p1_ed2 R),
    map_zero' := p1_eu (h 0) ⟨0, 0, by simp, by simp, by simp⟩,
    map_add' a b := eq_add_of_sub_eq' (p1_eu (by simpa using p1_es (h (a + b)) (h a)) (h b)),
    map_mul' a b := p1_eu (h (b ≫ a)) (p1_ec (h b) (h a)) },
  fun a => let ⟨f, e⟩ := p1_en R R a; ⟨f, p1_eu (h f) e⟩, h⟩
private lemma p1_xi [Module.Finite k A] {Z : p1_M k A} {E : p1_S k A} (h : IsExt1Functor Z E) : Injective E := by
 obtain ⟨R⟩ := p1_eo h; obtain ⟨_, w, i⟩ := p1_xe Z; obtain ⟨T⟩ := p1_eo w
 obtain ⟨u, x⟩ := p1_eh R T (𝟙 Z); obtain ⟨v, y⟩ := p1_eh T R (𝟙 Z)
 exact p1_ir i u v (p1_eu (by simpa using p1_ec x y) (p1_ed2 R))
private lemma p1_x0 {Z : p1_M k A} {E : p1_S k A} (h : IsExt1Functor Z E) : IsZero E ↔ Injective Z.obj :=
 let ⟨R⟩ := p1_eo h; (iff_id_eq_zero E).trans ((p1_e0 (p1_ed2 R)).trans
  ⟨fun ⟨_, q, a, b, e⟩ => p1_ir q a b e, fun i => ⟨Z.obj, i, 𝟙 _, 𝟙 _, comp_id _⟩⟩)
private lemma p1_xs [Module.Finite k A] (E : p1_S k A) (hE : Injective E) :
 ∃ (Z : p1_M k A) (F : p1_S k A), IsExt1Functor Z F ∧ Nonempty (E ≅ F) := by
 obtain ⟨W, G, i, _, hG, _⟩ := p1_ei E; let r : G ⟶ E := factorThru (𝟙 E) i
 have ir : i ≫ r = 𝟙 E := comp_factorThru _ _
 obtain ⟨R⟩ := p1_eo hG; obtain ⟨g, hs, hm⟩ := p1_ee R; obtain ⟨f, hf⟩ := hs (r ≫ i : End G)
 let iW := (p1_sr k W).toAlgebra' fun c x => (p1_sc c x).symm; let _ := iW
 have _ : Module.Finite k (End W) := @(Module.ext' (p1_hk k W W) iW.toModule fun c x => p1_sc c x).rec
  _ _ (fun m _ => @Module.Finite k (End W) _ _ m) (p1_hf k W W) _
 have ⟨q, hq, gq⟩ : ∃ q : End W, q * q = q ∧ g q = g f := by
  have gf : g f * g f = g f := by rw [hf]; change (r ≫ i) ≫ r ≫ i = _; simp [← assoc i, ir]
  let B := Algebra.adjoin k ({f} : Set (End W))
  let L := LinearMap.mulLeft k (⟨f, Algebra.self_mem_adjoin_singleton k f⟩ : B)
  obtain ⟨m, h⟩ := eventually_atTop.mp (eventually_isCompl_ker_pow_range_pow L)
  let n := m + 1; obtain ⟨u, hu, _, ⟨w, rfl⟩, he⟩ := mem_sup.mp ((h n (le_succ m)).codisjoint.eq_top.symm ▸ (trivial : (1 : B) ∈ ⊤))
  have pw : ∀ t (x : B), ((L ^ t) x).1 = f ^ t * x.1 := fun t => Nat.rec (by simp) (fun _ i x => by rw [pow_succ', pow_succ']; exact (p1_g (f * ·) (i x)).trans (mul_assoc _ _ _).symm) t
  have e1 : u.1 + f ^ n * w.1 = 1 := by simpa [pw] using p1_g Subtype.val he
  have fu : f ^ n * u.1 = 0 := by simpa [pw] using p1_g Subtype.val hu
  have cw : Commute w.1 f := Algebra.adjoin_induction (by rintro _ rfl; rfl) (commutes · f)
   (fun _ _ _ _ => Commute.add_left) (fun _ _ _ _ => Commute.mul_left) w.2
  have fn : g (f ^ n) = g f := (map_pow g f n).trans ((show IsIdempotentElem (g f) from gf).pow_succ_eq m)
  refine ⟨f ^ n * w.1, ?_, by
   have d := p1_g (g f * g ·) e1
   simp only [p1_3, map_mul, map_one, mul_one, mul_add, fn, ← mul_assoc, gf, show g f * g u.1 = 0 by rw [← fn, ← map_mul, fu, p1_0], zero_add] at d
   rwa [map_mul, fn]⟩
  conv_rhs => rw [← mul_one (f ^ n * w.1), ← e1, mul_add, show f ^ n * w.1 * u.1 = 0 by rw [(cw.pow_right n).symm.eq, mul_assoc, fu, mul_zero], zero_add]
 let qh := (q : W ⟶ W).hom; let j : of Aᵐᵒᵖ (range qh.hom) ⟶ W.obj := ofHom (range qh.hom).subtype
 let Z : p1_M k A := ⟨_, p1_fm j (p1_lk j fun _ h => Subtype.ext h)⟩
 let v : Z ⟶ W := p1_m j; let p : W ⟶ Z := p1_m (ofHom qh.hom.rangeRestrict)
 obtain ⟨F, hF, _⟩ := p1_xe Z; obtain ⟨T⟩ := p1_eo hF
 obtain ⟨a, ha⟩ := p1_eh R T p; obtain ⟨b, hb⟩ := p1_eh T R v
 have e1 : a ≫ b = r ≫ i := (p1_eu (p1_ec ha hb) (hm q)).trans (gq.trans hf)
 have e2 : b ≫ a = 𝟙 F := p1_eu (p1_ec hb ha) ((show v ≫ p = 𝟙 Z by have o : qh ≫ qh = qh := p1_h hq; ext ⟨_, x, rfl⟩; exact p1_c o x).symm ▸ p1_ed2 T)
 exact ⟨Z, F, hF, ⟨⟨i ≫ a, b ≫ r, by rw [assoc, ← assoc a, e1, assoc r, ← assoc i, ir, id_comp],
  by rw [assoc, ← assoc r, ← e1, assoc a, e2, comp_id, e2]⟩⟩⟩
private lemma p1_cn {U V C J D : p1_M k A} {u : U ⟶ V} {v : V ⟶ C} {uv : u.hom ≫ v.hom = 0}
 (s1 : (mk u.hom v.hom uv).ShortExact) {j : U ⟶ J} {q : J ⟶ D} {jq : j.hom ≫ q.hom = 0}
 (s2 : (mk j.hom q.hom jq).ShortExact) {g : V ⟶ J} {w : C ⟶ D} (hg : u ≫ g = j) (hw : v ≫ w = g ≫ q) :
 ∃ h : (lift v.hom g.hom : V.obj ⟶ (p1_fb C J).obj) ≫ desc w.hom (-q.hom) = 0, (mk _ _ h).ShortExact :=
 ⟨by simp [comp_neg, show v.hom ≫ w.hom = _ from p1_h hw], p1_se ((p1_x _).mpr fun z hz => by
   obtain ⟨x, hx⟩ := (p1_s v.hom).mp s1.epi_g (p1_F z)
   obtain ⟨a, ha⟩ := (p1_x _).mp s2.exact (g x - p1_G z) (by
    change q.hom _ = 0; rw [map_sub, show q.hom (g x) = w.hom (v x) from (p1_c (p1_h hw) x).symm, show v x = p1_F z from hx, sub_eq_add_neg]
    exact (by simpa using (p1_c (p1_bd (𝟙 _) w.hom (-q.hom)) z).symm : w.hom (p1_F z) + (-q.hom) (p1_G z) = _).trans hz)
   exact ⟨x - u a, p1_bj ((p1_c (lift_fst v.hom g.hom) _).trans (by change v.hom _ = _; rw [map_sub, show v.hom (u a) = 0 from p1_c uv a, sub_zero]; exact hx))
    ((p1_c (lift_snd v.hom g.hom) _).trans (by change g.hom _ = _; rw [map_sub, show g.hom (u a) = j.hom a from p1_c (p1_h hg) a, show j.hom a = g.hom x - p1_G z from ha, sub_sub_cancel]))⟩)
  (p1_lk _ fun x h => by
   obtain ⟨a, rfl⟩ := (p1_x _).mp s1.exact x ((p1_c (lift_fst v.hom g.hom) x).symm.trans ((p1_g p1_F h).trans (p1_0 _)))
   rw [show a = 0 from (p1_i j.hom).mp s2.mono_f ((p1_c (p1_h hg) a).symm.trans
    (((p1_c (lift_snd v.hom g.hom) (u a)).symm.trans (p1_g p1_G h)).trans (by simp))), p1_0])
  ((p1_s _).mpr fun y => let ⟨e, c⟩ := (p1_s q.hom).mp s2.epi_g (-y)
   ⟨p1_T e, (p1_c (inr_desc w.hom (-q.hom)) e).trans (neg_eq_iff_eq_neg.mpr c)⟩)⟩
private lemma p1_cm2 {K P X : p1_M k A} {E : p1_S k A} {i : K ⟶ P} {p : P ⟶ X} {ip : i.hom ≫ p.hom = 0}
 (s : (mk i.hom p.hom ip).ShortExact) (R : p1_er K E) {u : P ⟶ R.I} {c : X ⟶ R.C} (hu : i ≫ u = R.j)
 (hc : p ≫ c = u ≫ R.p) {M : p1_M k A} (g : M ⟶ X) (hg : R.b.app (op M) (g ≫ c) = 0) :
 ∃ l : M ⟶ P, l ≫ p = g :=
 let ⟨w, hw⟩ := (p1_nx _ _ R.hb).mp R.ex M (g ≫ c) hg
 let ⟨l, hl⟩ := p1_sl (Y := p1_fb X R.I) (f := p1_m (lift p.hom u.hom)) (g := p1_m (desc c.hom (-R.p.hom)))
  (p1_cn s R.se hu hc).choose_spec (p1_m (lift g.hom w.hom)) (p1_u (by simp [comp_neg, show w.hom ≫ R.p.hom = _ from p1_h hw]))
 ⟨l, p1_u (by simpa using p1_g (· ≫ fst) (p1_h hl))⟩
private lemma p1_sj [Module.Finite k A] {X K P : p1_M k A} {F : p1_S k A} (hX : p1_d X.obj)
 (np : ¬Projective X.obj) (hF : IsStableHomFunctor X F) (i : K ⟶ P) (p : P ⟶ X)
 (pc : IsProjectiveCoverSeq i.hom p.hom) : Injective F ↔ Injective P.obj := by
 obtain ⟨q, s, hk⟩ := hF; obtain ⟨pp, ip, se, mn⟩ := pc
 have kp : ∀ M g, q.app (op M) g = 0 ↔ ∃ h : M ⟶ P, h ≫ p = g := fun M g =>
  (hk M g).trans ((p1_pf pp p.hom se.epi_g g.hom).trans ⟨fun ⟨h, e⟩ => ⟨p1_m h, p1_u e⟩, fun ⟨h, e⟩ => ⟨h.hom, p1_h e⟩⟩)
 refine ⟨fun _ => ?_, fun pi => let z : p1_y.map p ≫ q = 0 := by ext M h; exact (kp M.unop _).mpr ⟨h, rfl⟩
  p1_xi ⟨P, X, i, p, ip, q, z, pi, se, (p1_ne q).mpr s, (p1_nx _ _ z).mpr fun M g => (kp M g).mp⟩⟩
 obtain ⟨E, hE, _⟩ := p1_xe K; obtain ⟨R⟩ := p1_eo hE; have _ := R.ij; have _ := se.mono_f
 let u : P ⟶ R.I := p1_m (factorThru R.j.hom i.hom); have hu : i ≫ u = R.j := p1_u (comp_factorThru _ _)
 obtain ⟨c, hc⟩ := p1_sd se (u ≫ R.p) (by rw [← assoc, hu]; exact p1_u R.jp)
 obtain ⟨a, ha⟩ := p1_sl2 q s hk E (R.b.app _ c)
 have aa : ∀ M g, a.hom.app (op M) (q.app _ g) = R.b.app _ (g ≫ c) := fun M g => (ha M g).trans (p1_nn R.b g c).symm
 have _ := (p1_tm a).mpr (p1_mz a.hom fun M x e => let ⟨g, o⟩ := s M x
  o ▸ (kp M g).mpr (p1_cm2 se R hu hc g ((aa M g).symm.trans (o.symm ▸ e))))
 let d := factorThru (𝟙 F) a; obtain ⟨r, hr⟩ := p1_yl R.b q (s R.C) d.hom
 obtain ⟨v, hv⟩ := (kp R.I (R.p ≫ r)).mp ((hr _ _).symm.trans ((p1_g (d.hom.app _) (p1_nc R.hb R.I (𝟙 R.I))).trans (p1_0 _)))
 rcases p1_el hX (c ≫ r).hom with ⟨z, hz⟩ | ⟨z, hz⟩
 · have _ : Epi (z.1 : X.obj ⟶ X.obj) := have zi : (z⁻¹ : (End X.obj)ˣ).1 ≫ z.1 = 𝟙 X.obj := z.val_inv; ⟨fun _ _ m => by simpa [← assoc, zi] using p1_g ((z⁻¹ : (End X.obj)ˣ).1 ≫ ·) m⟩
   have _ := se.epi_g; let f := (u ≫ v).hom
   have ep := mn _ f (by rw [show f ≫ p.hom = p.hom ≫ z.1 from (p1_h (by rw [assoc, hv, ← assoc, ← hc, assoc] : (u ≫ v) ≫ p = p ≫ c ≫ r)).trans (p1_g (p.hom ≫ ·) hz.symm)]; exact epi_comp _ _)
   let _ := p1_km k P.obj; have _ : Module.Finite k P.obj := P.2
   have _ := (p1_i f).mpr (OrzechProperty.injective_of_surjective_endomorphism (p1_kl k f) ((p1_s f).mp ep))
   have _ := isIso_of_mono_of_epi f; exact p1_ir R.ij u.hom (v.hom ≫ inv f) (by rw [← assoc]; exact IsIso.hom_inv_id f)
 · obtain ⟨w, hw⟩ := (kp X (𝟙 X - c ≫ r)).mp ((map_sub (q.app _).hom _ _).trans (p1_8.mpr
    ((p1_nc (p1_h (comp_factorThru (𝟙 F) a)) X (q.app _ (𝟙 X))).symm.trans
     ((p1_g (d.hom.app _) ((aa X _).trans (p1_g (R.b.app _) (id_comp c)))).trans (hr X c)))))
   exact (np (p1_pr pp ((z⁻¹ : (End X.obj)ˣ).1 ≫ w.hom) p.hom (by rw [assoc, show w.hom ≫ p.hom = z.1 from (p1_h hw).trans hz.symm]; exact z.val_inv))).elim
private def p1_mr {Z I C : p1_M k A} (j : Z ⟶ I) (p : I ⟶ C) (jp : j.hom ≫ p.hom = 0)
 (i : Injective I.obj) (s : (mk j.hom p.hom jp).ShortExact) : Σ E : p1_S k A, p1_er Z E :=
 let S := p1_ck p s.epi_g; ⟨S.1, ⟨I, C, j, p, jp, S.2.1, S.2.2.2.choose, i, s, S.2.2.1, S.2.2.2.choose_spec⟩⟩
private lemma p1_bi {E F : ModuleCat.{0} Aᵐᵒᵖ} (a : Injective E) (b : Injective F) : Injective (E ⊞ F) :=
 ⟨fun g u _ => ⟨lift (factorThru (g ≫ fst) u) (factorThru (g ≫ snd) u), by apply biprod.hom_ext <;> simp⟩⟩
private lemma p1_sx {X Y Z : p1_M k A} {E F G : p1_S k A} (R : p1_er X E) (S : p1_er Y F)
 (T : p1_er Z G) {u : X ⟶ Y} {v : Y ⟶ Z} {uv : u.hom ≫ v.hom = 0} (se : (mk u.hom v.hom uv).ShortExact)
 {a1 : E ⟶ F} {a2 : F ⟶ G} (m1 : p1_em R S u a1) (m2 : p1_em S T v a2) :
 ∃ h : a1.hom ≫ a2.hom = 0, (mk a1.hom a2.hom h).Exact := by
 refine ⟨p1_h ((p1_e0 (p1_ec m1 m2)).mpr ⟨R.I.obj, R.ij, 0, 0, zero_comp.trans uv.symm⟩), (p1_nx _ _ _).mpr fun M x hx => ?_⟩
 have _ := R.ij; have _ := se.mono_f; let k1 : Y ⟶ R.I := p1_m (factorThru R.j.hom u.hom)
 have hk : u ≫ k1 = R.j := p1_u (comp_factorThru _ _)
 let j : Y ⟶ p1_fb R.I T.I := p1_m (lift k1.hom (v.hom ≫ T.j.hom))
 have j0 : ∀ b, p1_G (j b) = 0 → ∃ a, u a = b := fun b h => (p1_x _).mp se.exact b
  ((p1_i T.j.hom).mp T.se.mono_f (((p1_c (lift_snd _ _) b).symm.trans h).trans (p1_0 _).symm))
 have j1 : ∀ z, j (u z) = p1_N (R.j z) := fun z => p1_bj
  ((p1_c (lift_fst _ _) (u z)).trans ((p1_c (p1_h hk) z).trans (p1_c (inl_fst (Y := T.I.obj)) _).symm))
  ((p1_c (lift_snd _ _) (u z)).trans (((p1_g T.j.hom (p1_c uv z)).trans (p1_0 T.j.hom.hom)).trans (p1_c (inl_snd (X := R.I.obj) (Y := T.I.obj)) _).symm))
 have mj := p1_lk j.hom fun b h => by
  obtain ⟨a, rfl⟩ := j0 b ((p1_g p1_G h).trans (p1_0 _))
  rw [show a = 0 from (p1_i R.j.hom).mp R.se.mono_f (((p1_c (inl_fst (Y := T.I.obj)) _).symm.trans (p1_g p1_F ((j1 a).symm.trans h))).trans (by simp)), p1_0]
 let d : p1_fb R.I T.I ⟶ p1_fc j := p1_m (π j.hom); have sB := p1_se (p1_cx j.hom) mj inferInstance
 let P := p1_mr j d (p1_O _) (p1_bi R.ij T.ij) sB; have gu : R.j ≫ p1_m p1_N = u ≫ j := p1_u (hom_ext (p1_e fun z => (j1 z).symm))
 obtain ⟨cu, hu⟩ := p1_sd R.se (p1_m p1_N ≫ d) (by rw [← assoc, gu, assoc, show j ≫ d = 0 from p1_u (p1_O _), comp_zero])
 obtain ⟨cv, hv⟩ := p1_sd (f := j) (g := d) sB (p1_m p1_G ≫ T.p) (p1_u (by simp [j, T.jp]))
 obtain ⟨b1, mb1, e1⟩ := p1_ek R P.2 gu hu
 obtain ⟨b2, mb2, e2⟩ := p1_ek P.2 T (f := v) (g := p1_m snd) (p1_u (lift_snd _ _)) hv
 obtain ⟨p, mp⟩ := p1_eh P.2 S (𝟙 Y); obtain ⟨q, mq⟩ := p1_eh S P.2 (𝟙 Y)
 have qp : q ≫ p = 𝟙 F := p1_eu (p1_ec mq mp) (by simpa using p1_ed2 S)
 obtain ⟨f', hf⟩ := (p1_ne P.2.b).mp P.2.ep M (q.hom.app _ x); let f : M ⟶ p1_fc j := f'
 obtain ⟨s', hs⟩ := (p1_nx _ _ T.hb).mp T.ex M (f ≫ cv) ((p1_nc e2 M f).symm.trans
  ((p1_g (b2.hom.app _) hf).trans ((p1_nc (p1_h (p1_eu (p1_ec mq mb2) (by simpa using m2))) M x).trans hx))); let s : M ⟶ T.I := s'
 let r : T.I ⟶ p1_fb R.I T.I := p1_m inr; let f1 := f - (s ≫ r) ≫ d
 have fv : f1 ≫ cv = 0 := by
  rw [sub_comp, assoc, assoc, hv, ← assoc r, show r ≫ p1_m p1_G = 𝟙 _ from p1_u inr_snd, id_comp, show s ≫ T.p = f ≫ cv from hs, sub_self]
 obtain ⟨t, ht⟩ := p1_ml cu (p1_lk cu.hom fun a h => by
  obtain ⟨e, rfl⟩ := (p1_s R.p.hom).mp R.se.epi_g a
  obtain ⟨b, hb⟩ := (p1_x _).mp sB.exact (p1_N e) ((p1_c (p1_h hu) e).symm.trans h)
  obtain ⟨z, rfl⟩ := j0 b ((p1_g p1_G hb).trans (p1_c inl_snd e))
  rw [← show R.j.hom z = e from (p1_c (inl_fst (Y := T.I.obj)) _).symm.trans ((p1_g p1_F ((j1 z).symm.trans hb)).trans (p1_c (inl_fst (Y := T.I.obj)) e))]; exact p1_c R.jp z) f1 fun m => by
  obtain ⟨e, he⟩ := (p1_s d.hom).mp sB.epi_g (f1 m)
  obtain ⟨c, hc⟩ := (p1_x _).mp T.se.exact (p1_G e) ((p1_c (p1_h hv) e).symm.trans ((p1_g cv he).trans (p1_c (p1_h fv) m)))
  obtain ⟨b, rfl⟩ := (p1_s v.hom).mp se.epi_g c
  exact ⟨R.p (p1_F (e - j b)), (p1_c (p1_h hu) _).trans ((p1_g d (p1_bj (p1_c (inl_fst (Y := T.I.obj)) _)
   ((p1_c (inl_snd (X := R.I.obj) (Y := T.I.obj)) _).trans ((map_sub p1_G.hom e _).trans (p1_8.mpr (hc.symm.trans (p1_c (lift_snd k1.hom (v.hom ≫ T.j.hom)) b).symm))).symm))).trans
   ((map_sub d.hom.hom e _).trans (((p1_g (d.hom.hom e - ·) (p1_c (p1_O j.hom) b)).trans (sub_zero _)).trans he)))⟩
 rw [← (p1_eu (p1_ec mb1 mp) (by simpa using m1) : b1 ≫ p = a1)]
 exact ⟨R.b.app _ t, (p1_g (p.hom.app _) ((p1_nc e1 M t).trans ((p1_g (P.2.b.app _) ht).trans
  (((map_sub (P.2.b.app _).hom f _).trans ((p1_g (_ - ·) (p1_nc P.2.hb M (s ≫ r))).trans (sub_zero _))).trans hf)))).trans (p1_nc (p1_h qp) M x)⟩
private def p1_sg {C : Type*} [Category C] [Preadditive C] {X Y : C} (b : Bool) (f : X ⟶ Y) : X ⟶ Y :=
 bif b then -f else f
private lemma p1_ai {X E C : p1_M k A} (J : p1_M k A) {j : X ⟶ E} {q : E ⟶ C} {h : j.hom ≫ q.hom = 0}
 (s : (mk j.hom q.hom h).ShortExact) :
 ∃ w : (biprod.map j.hom (𝟙 J.obj) : (p1_fb X J).obj ⟶ (p1_fb E J).obj) ≫ (fst ≫ q.hom) = 0, (mk _ _ w).ShortExact :=
 ⟨by simp [h], p1_se ((p1_x _).mpr fun z e => let ⟨c, r⟩ := (p1_x _).mp s.exact (p1_F z) e
   ⟨p1_N c + p1_T (p1_G z), p1_bj (by simp only [p1_3, ← p1_9]; simpa using r) (by simp only [p1_3, ← p1_9]; simp)⟩)
  (p1_lk _ fun z e => p1_bj ((p1_i j.hom).mp s.mono_f (((p1_c (map_fst j.hom (𝟙 J.obj)) z).symm.trans (p1_g p1_F e)).trans (by simp)))
   (((p1_c (map_snd j.hom (𝟙 J.obj)) z).symm.trans (p1_g p1_G e)).trans (by simp)))
  ((p1_s _).mpr fun y => let ⟨e, r⟩ := (p1_s q.hom).mp s.epi_g y; ⟨p1_N e, (p1_g q (p1_c inl_fst e)).trans r⟩)⟩
private lemma p1_sb {Z : ℕ → p1_M k A} {d : ∀ n, Z n ⟶ Z (n + 1)} {E : ℕ → p1_M k A}
 {j : ∀ n, Z n ⟶ E n} {q : ∀ n, E n ⟶ Z (n + 3)} {g : ∀ n, E n ⟶ E (n + 1)}
 (hI : ∀ n, Injective (E n).obj) (hj : ∀ n, (j n).hom ≫ (q n).hom = 0)
 (hs : ∀ n, (mk (j n).hom (q n).hom (hj n)).ShortExact)
 (gd : ∀ n, j n ≫ g n = d n ≫ j (n + 1) ∧ q n ≫ d (n + 3) = g n ≫ q (n + 1))
 (d0 : (d 0).hom ≫ (d 1).hom = 0) (s0 : (mk (d 0).hom (d 1).hom d0).ShortExact) {k0 : Z 1 ⟶ E 0}
 (hk : d 0 ≫ k0 = j 0) (d2 : d 1 ≫ d 2 = k0 ≫ q 0) :
 ∀ n, ∃ (a b c : Bool) (K L : p1_M k A) (u : p1_fb (Z n) K ⟶ p1_fb (Z (n + 1)) L)
  (v : p1_fb (Z (n + 1)) L ⟶ Z (n + 2)) (w : p1_fb (Z (n + 1)) L ⟶ p1_fb (E n) K)
  (uv : u.hom ≫ v.hom = 0), Injective K.obj ∧ Injective L.obj ∧ (mk u.hom v.hom uv).ShortExact ∧
  p1_m inl ≫ u ≫ p1_m fst = p1_sg a (d n) ∧ p1_m inl ≫ v = p1_sg b (d (n + 1)) ∧
  u ≫ w = p1_m (biprod.map (j n).hom (𝟙 K.obj)) ∧ v ≫ p1_sg c (d (n + 2)) = w ≫ p1_m (fst ≫ (q n).hom)
 | 0 => let O := p1_f0 k A; have i : Injective O.obj := ⟨fun _ _ _ => ⟨0, hom_ext (p1_e fun _ => rfl)⟩⟩
  ⟨false, false, false, O, O, p1_m (biprod.map (d 0).hom (𝟙 O.obj)), p1_m (fst ≫ (d 1).hom),
   p1_m (biprod.map k0.hom (𝟙 O.obj)), _, i, i, (p1_ai O s0).choose_spec, p1_u (by simp [p1_sg]), p1_u (by simp [p1_sg]),
   p1_u (by apply biprod.hom_ext <;> apply hom_ext' <;> simp [show (d 0).hom ≫ k0.hom = _ from p1_h hk]), p1_u (by simp [show (d 1).hom ≫ (d 2).hom = _ from p1_h d2, p1_sg])⟩
 | n + 1 => by
  obtain ⟨a, b, c, K, L, u, v, w, _, i1, i2, sv, hu, hv, uw, vw⟩ := p1_sb hI hj hs gd d0 s0 hk d2 n
  let sU := (p1_ai K (hs n)).choose_spec; obtain ⟨_, sx⟩ := p1_cn sv sU uw vw
  have _ := hI (n + 1); have _ := i2; have _ := sU.mono_f
  let mj : ∀ m (J : p1_M k A), p1_fb (Z m) J ⟶ p1_fb (E m) J := fun m J => p1_m (biprod.map (j m).hom (𝟙 J.obj))
  let mq : ∀ m (J : p1_M k A), p1_fb (E m) J ⟶ Z (m + 3) := fun m _ => p1_m (fst ≫ (q m).hom)
  let t : p1_fb (E n) K ⟶ p1_fb (E (n + 1)) L := p1_m (lift
   (desc (p1_sg a (g n)).hom (inr ≫ u.hom ≫ fst ≫ (j (n + 1)).hom)) (factorThru (u.hom ≫ snd) (mj n K).hom))
  have hw : mj n K ≫ t = u ≫ mj (n + 1) L := p1_u (by
   apply biprod.hom_ext
   · apply hom_ext'
     · have e := p1_g (· ≫ (j (n + 1)).hom) (p1_h hu); have g1 : (j n).hom ≫ (g n).hom = _ := p1_h (gd n).1
       cases a <;> dsimp only [p1_sg, cond, t, mj, p1_o] at e ⊢ <;>
        simp only [p1_n, neg_comp, comp_neg, assoc, g1, lift_fst, biprod.inl_map_assoc, inl_desc, map_fst] at e ⊢ <;> exact e.symm
     · simp [t, mj]
   · simp [t, mj])
  have qw : mq n K ≫ p1_sg a (d (n + 3)) = t ≫ mq (n + 1) L := p1_u (by
   apply hom_ext'
   · cases a <;> simp [mq, t, p1_sg, p1_n, neg_comp, comp_neg, show (q n).hom ≫ (d (n + 3)).hom = _ from p1_h (gd n).2]
   · simp [mq, t, assoc, hj (n + 1)])
  obtain ⟨r, hr⟩ := p1_sd sv (mj (n + 1) L - w ≫ t) (by rw [comp_sub, ← assoc, uw, hw, sub_self])
  refine ⟨b, c, !a, L, _, p1_m (lift v.hom w.hom), p1_m (desc (p1_sg c (d (n + 2))).hom (-(mq n K).hom)),
   p1_m (desc r.hom t.hom), _, i2, p1_bi (hI n) i1, sx, (p1_g (_ ≫ ·) (p1_u (lift_fst _ _))).trans hv,
   p1_u (inl_desc _ _), p1_u (lift_desc.trans (by have e : v.hom ≫ r.hom = (mj (n + 1) L).hom - w.hom ≫ t.hom := p1_h hr; rw [e, sub_add_cancel])), p1_u (by
    have _ := sv.epi_g; apply hom_ext'
    · refine (p1_7 v.hom).mp (by
       rw [p1_o, p1_o, inl_desc_assoc, inl_desc_assoc]
       exact p1_h (show v ≫ p1_sg c (d (n + 2)) ≫ p1_sg (!a) (d (n + 3)) = v ≫ r ≫ mq (n + 1) L by
        rw [show p1_sg c (d (n + 2)) ≫ p1_sg (!a) (d (n + 3)) = -(p1_sg c (d (n + 2)) ≫ p1_sg a (d (n + 3)))
         by cases a <;> simp [p1_sg], comp_neg, ← assoc, vw, assoc, qw, ← assoc v, hr, sub_comp,
         show mj (n + 1) L ≫ mq (n + 1) L = 0 from p1_u (by simp [mj, mq, hj (n + 1)]), zero_sub, assoc]))
    · rw [p1_o, p1_o, inr_desc_assoc, inr_desc_assoc]; exact p1_h (show p1_m (-(mq n K).hom) ≫ p1_sg (!a) (d (n + 3)) = t ≫ mq (n + 1) L by rw [← qw]; cases a <;> exact p1_u (by simp [p1_sg, p1_n, neg_comp, comp_neg])))⟩
section
variable [Module.Finite k A]
private def p1_oz (K P X : p1_M k A) : ℕ → p1_M k A
 | 0 => K | 1 => P | 2 => X | n + 3 => (p1_hl (p1_oz K P X n)).choose_spec.choose
private def p1_od {K P X : p1_M k A} (i : K ⟶ P) (p : P ⟶ X) (d : X ⟶ p1_oz K P X 3)
 (s : ∀ n, (p1_oz K P X n ⟶ p1_oz K P X (n + 1)) → (p1_oz K P X (n + 3) ⟶ p1_oz K P X (n + 4))) :
 ∀ n, p1_oz K P X n ⟶ p1_oz K P X (n + 1)
 | 0 => i | 1 => p | 2 => d | n + 3 => s n (p1_od i p d s n)
private lemma p1_xo {K P X : p1_M k A} (i : K ⟶ P) (p : P ⟶ X) (pc : IsProjectiveCoverSeq i.hom p.hom) :
 ∃ (Z : ℕ → p1_M k A) (d : ∀ n, Z n ⟶ Z (n + 1)), IsMinimalCosyzygyOrbit i p Z d := by
 obtain ⟨_, _, se, _⟩ := pc; let Z := p1_oz K P X
 let E := fun n => (p1_hl (Z n)).choose; let t := fun n => (p1_hl (Z n)).choose_spec.choose_spec
 let j : ∀ n, Z n ⟶ E n := fun n => (t n).choose; let q : ∀ n, E n ⟶ Z (n + 3) := fun n => (t n).choose_spec.choose
 have h : ∀ n, IsInjectiveHullSeq (j n).hom (q n).hom := fun n => (t n).choose_spec.choose_spec
 have _ := (h 0).1; let i0 : Z 0 ⟶ P := i; have _ : Mono i0.hom := se.mono_f
 let k0 : P ⟶ E 0 := p1_m (factorThru (j 0).hom i0.hom); have hk : i ≫ k0 = j 0 := p1_u (comp_factorThru (j 0).hom i0.hom)
 have h2 := p1_sd se (k0 ≫ q 0) (by rw [← assoc, hk]; exact p1_u (h 0).2.choose)
 have s : ∀ n (f : Z n ⟶ Z (n + 1)), ∃ a b, j n ≫ a = f ≫ j (n + 1) ∧ q n ≫ b = a ≫ q (n + 1) := fun n f =>
  have _ := (h (n + 1)).1; have _ := (h n).2.choose_spec.1.mono_f
  have x : j n ≫ p1_m (factorThru (f ≫ j (n + 1)).hom (j n).hom) = f ≫ j (n + 1) := p1_u (comp_factorThru _ _)
  let ⟨b, y⟩ := p1_sd (h n).2.choose_spec.1 (_ ≫ q (n + 1)) (by rw [← assoc, x]; exact p1_u (by simp [(h (n + 1)).2.choose]))
  ⟨_, b, x, y⟩
 let d := p1_od i p h2.choose fun n f => (s n f).choose_spec.choose
 exact ⟨Z, d, E, j, q, .refl K, .refl P, .refl X, k0, fun n => (s n (d n)).choose, h, rfl, rfl,
  hk.trans (id_comp _).symm, (p1_g (p ≫ ·) (id_comp _)).trans h2.choose_spec, fun n => (s n (d n)).choose_spec.choose_spec⟩
private lemma p1_xr {K P X : p1_M k A} (i : K ⟶ P) (p : P ⟶ X) (F : p1_S k A)
 (pc : IsProjectiveCoverSeq i.hom p.hom) (hF : IsStableHomFunctor X F) (Z : ℕ → p1_M k A)
 (d : ∀ n, Z n ⟶ Z (n + 1)) (ho : IsMinimalCosyzygyOrbit i p Z d) :
 ∃ (I : ℕ → p1_S k A) (a : F ⟶ I 0) (b : ∀ n, I n ⟶ I (n + 1)), IsARCoresolution F I a b Z d := by
 obtain ⟨qF, sF, kF⟩ := hF; obtain ⟨pp, ip, se, _⟩ := pc
 obtain ⟨E, j, q, e0, e1, e2, g0, g, hh, hd0, hd1, hg0, hd2, gd⟩ := ho
 have f0 : d 0 = e0.hom ≫ i ≫ e1.inv := by rw [← assoc, ← hd0, assoc, e1.hom_inv_id, comp_id]
 have f1 : d 1 = e1.hom ≫ p ≫ e2.inv := by rw [← assoc, ← hd1, assoc, e2.hom_inv_id, comp_id]
 have z0 : (d 0).hom ≫ (d 1).hom = 0 := p1_h (by rw [f0, f1]; simp [assoc, e1.inv_hom_id_assoc, ← assoc i, show i ≫ p = 0 from p1_u ip] : d 0 ≫ d 1 = 0)
 let mi : ∀ {U V : p1_M k A}, (U ≅ V) → (U.obj ≅ V.obj) := (ObjectProperty.ι _).mapIso
 have s0 : (mk (d 0).hom (d 1).hom z0).ShortExact := shortExact_of_iso (ShortComplex.isoMk (mi e0.symm) (mi e1.symm) (mi e2.symm)
  (p1_h (by rw [f0, e0.inv_hom_id_assoc] : e0.inv ≫ d 0 = i ≫ e1.inv)) (p1_h (by rw [f1, e1.inv_hom_id_assoc] : e1.inv ≫ d 1 = p ≫ e2.inv))) se
 let kA := e1.hom ≫ g0; let c := e2.inv ≫ d 2
 have k0 : d 0 ≫ kA = j 0 := by rw [← assoc, hd0, assoc, hg0, e0.hom_inv_id_assoc]
 have d2 : d 1 ≫ d 2 = kA ≫ q 0 := by simp [f1, kA, assoc, hd2]
 let pk := fun n => p1_mr (j n) (q n) (hh n).2.choose (hh n).1 (hh n).2.choose_spec.1
 let I := fun n => (pk n).1; let R := fun n => (pk n).2
 let dm := fun n => p1_ek (R n) (R (n + 1)) (gd n).1 (gd n).2
 let b : ∀ n, I n ⟶ I (n + 1) := fun n => (dm n).choose
 have bc := fun n => p1_nc (dm n).choose_spec.2
 have gm : ∀ {U V : p1_M k A} {G H} {S : p1_er U G} {T : p1_er V H} {f a} (s : Bool),
  p1_em S T f a → p1_em S T (p1_sg s f) (p1_sg s a) := fun s h => by
  cases s; · exact h
  · simpa [p1_sg] using p1_es (⟨0, 0, by simp, by simp, by simp⟩ : p1_em _ _ 0 0) h
 have bx : ∀ n, ∃ h : (b n).hom ≫ (b (n + 1)).hom = 0, (mk (b n).hom (b (n + 1)).hom h).Exact := fun n => by
  obtain ⟨su, sv, _, K, L, u, v, _, _, i1, i2, sv0, hu, hv, _, _⟩ :=
   p1_sb (fun m => (hh m).1) (fun m => (hh m).2.choose) (fun m => (hh m).2.choose_spec.1) gd z0 s0 k0 d2 n
  let mr := fun m (J : p1_M k A) (i : Injective J.obj) => let s := p1_ai J (R m).se
   p1_mr (Z := p1_fb (Z m) J) (I := p1_fb (E m) J) (p1_m _) (p1_m _) s.choose (p1_bi (hh m).1 i) s.choose_spec
  have bi : ∀ m J i, ∃ (x : I m ⟶ (mr m J i).1) (y : _ ⟶ I m), p1_em (R m) (mr m J i).2 (p1_m inl) x ∧
   p1_em (mr m J i).2 (R m) (p1_m fst) y ∧ x ≫ y = 𝟙 _ ∧ y ≫ x = 𝟙 _ := fun m J i =>
   let ⟨x, mx⟩ := p1_eh (R m) (mr m J i).2 (p1_m inl); let ⟨y, my⟩ := p1_eh (mr m J i).2 (R m) (p1_m fst)
   ⟨x, y, mx, my, p1_eu (p1_ec mx my) ((p1_u inl_fst : (p1_m inl : Z m ⟶ p1_fb (Z m) J) ≫ p1_m fst = 𝟙 _).symm ▸ p1_ed2 _),
    p1_8.mp ((p1_e0 (p1_es (p1_ec my mx) (p1_ed2 _))).mpr ⟨J.obj, i, -snd, inr,
     by rw [neg_comp, neg_eq_iff_eq_neg]; exact (eq_sub_of_add_eq' total).trans (neg_sub _ _).symm⟩)⟩
  obtain ⟨aU, bU, mU, _, _, u2⟩ := bi n K i1; obtain ⟨aV, bV, mV, nV, v1, v2⟩ := bi (n + 1) L i2
  obtain ⟨s1, k1⟩ := p1_eh (mr n K i1).2 (mr (n + 1) L i2).2 u; obtain ⟨s2, k2⟩ := p1_eh (mr (n + 1) L i2).2 (R (n + 2)) v
  have r1 : aU ≫ s1 ≫ bV = p1_sg su (b n) := p1_eu (p1_ec mU (p1_ec k1 nV)) (hu.symm ▸ gm su (dm n).choose_spec.1)
  have r2 : aV ≫ s2 = p1_sg sv (b (n + 1)) := p1_eu (p1_ec mV k2) (hv.symm ▸ gm sv (dm (n + 1)).choose_spec.1)
  obtain ⟨w, sx⟩ := p1_sx _ _ _ sv0 k1 k2
  refine ⟨p1_h (by
   have z : p1_sg su (b n) ≫ p1_sg sv (b (n + 1)) = 0 := by
    rw [← r1, ← r2, assoc, assoc, ← assoc bV, v2, id_comp]; exact p1_u (by simp [w])
   cases su <;> cases sv <;> simpa [p1_sg] using z : b n ≫ b (n + 1) = 0), (p1_nx _ _ _).mpr fun M x hx => ?_⟩
  obtain ⟨y, hy⟩ := (p1_nx _ _ w).mp sx M (aV.hom.app _ x) ((p1_nc (p1_h r2) M x).trans (by cases sv <;> simpa [p1_sg, p1_n] using hx))
  have t : (p1_sg su (b n)).hom.app _ (bU.hom.app _ y) = x := by
   rw [← r1]; change bV.hom.app _ (s1.hom.app _ ((bU ≫ aU).hom.app _ y)) = x
   rw [u2]; exact (p1_g (bV.hom.app _) hy).trans (p1_nc (p1_h v1) M x)
  exact ⟨bif su then -bU.hom.app _ y else bU.hom.app _ y, by cases su <;> simpa [p1_sg, p1_n] using t⟩
 obtain ⟨a, ha⟩ := p1_sl2 qF sF kF (I 0) ((R 0).b.app _ c)
 have aa : ∀ M f, a.hom.app (op M) (qF.app _ f) = (R 0).b.app _ (f ≫ c) := fun M f => (ha M f).trans (p1_nn (R 0).b f c).symm
 obtain ⟨t0, ht0⟩ := p1_sd s0 (kA ≫ g 0 - j 1) (by rw [comp_sub, ← assoc, k0, (gd 0).1, sub_self])
 have cd : d 2 ≫ d 3 = t0 ≫ q 1 := have _ := s0.epi_g; p1_u ((p1_7 (d 1).hom).mp (p1_h
  (by rw [← assoc, d2, assoc kA, (gd 0).2, ← assoc, eq_add_of_sub_eq ht0.symm, add_comp, assoc (d 1),
   show j 1 ≫ q 1 = 0 from p1_u (hh 1).2.choose, add_zero] : d 1 ≫ d 2 ≫ d 3 = d 1 ≫ t0 ≫ q 1)))
 have a0 : a.hom ≫ (b 0).hom = 0 := by
  ext M x; obtain ⟨f', rfl⟩ := sF M.unop x; let f : M.unop ⟶ X := f'; exact ((p1_g ((b 0).hom.app _) (aa _ f)).trans (bc 0 _ _)).trans
   ((p1_g ((R 1).b.app _) (by simp only [c, assoc, cd] : (f ≫ c) ≫ d 3 = ((f ≫ e2.inv) ≫ t0) ≫ q 1)).trans (p1_nc (R 1).hb _ _))
 have re : ∀ n, IsExt1Functor (Z n) (I n) := fun n => ⟨_, _, _, _, _, _, _, (R n).ij, (R n).se, (R n).ep, (R n).ex⟩
 refine ⟨I, a, b, a0, fun n => (bx n).choose, fun n => p1_xi (re n), re, fun n => p1_mp (dm n).choose_spec.1,
  p1_mz a.hom (fun M x hx => by
   obtain ⟨f', rfl⟩ := sF M x; let f : M ⟶ X := f'
   obtain ⟨l, hl⟩ := p1_cm2 s0 (R 0) k0 d2 (f ≫ e2.inv) ((p1_g ((R 0).b.app _) (assoc f _ _)).trans ((aa M f).symm.trans hx))
   exact (kF M f).mpr ⟨P.obj, pp, (l ≫ e1.hom).hom, p.hom, p1_h (by rw [assoc, ← hd1, ← assoc, hl, assoc, e2.inv_hom_id, comp_id] : (l ≫ e1.hom) ≫ p = f)⟩),
  (p1_nx _ _ a0).mpr (fun M x hx => by
   obtain ⟨f', rfl⟩ := (p1_ne (R 0).b).mp (R 0).ep M x; let f : M ⟶ Z 3 := f'
   obtain ⟨s', hs⟩ := (p1_nx _ _ (R 1).hb).mp (R 1).ex M (f ≫ d 3) ((bc 0 M f).symm.trans hx); let s : M ⟶ E 1 := s'
   let v1 : p1_fb (Z 2) (E 0) ⟶ Z 3 := p1_m (desc (d 2).hom (-(q 0).hom))
   let g2 : p1_fb (Z 2) (E 0) ⟶ E 1 := p1_m (desc (-t0.hom) (g 0).hom)
   obtain ⟨w, hw⟩ := p1_sl (Y := p1_fb (Z 3) (E 1)) (f := p1_m (lift v1.hom g2.hom)) (g := p1_m (desc (-d 3).hom (-(q 1).hom)))
    (p1_cn (p1_cn s0 (R 0).se k0 d2).choose_spec (R 1).se
     (p1_u (by simp [g2, comp_neg, show (d 1).hom ≫ t0.hom = kA.hom ≫ (g 0).hom - (j 1).hom from p1_h ht0]) : p1_m (lift (d 1).hom kA.hom) ≫ g2 = j 1)
     (p1_u (by
      have hL : inl ≫ desc (d 2).hom (-(q 0).hom) ≫ (-d 3).hom = inl ≫ desc (-t0.hom) (g 0).hom ≫ (q 1).hom := by
       rw [inl_desc_assoc, inl_desc_assoc, show (-d 3).hom = -(d 3).hom from rfl, show (-t0.hom) = -(t0.hom) from rfl, comp_neg, neg_comp, show (d 2).hom ≫ (d 3).hom = t0.hom ≫ (q 1).hom from p1_h cd]
      have hR : inr ≫ desc (d 2).hom (-(q 0).hom) ≫ (-d 3).hom = inr ≫ desc (-t0.hom) (g 0).hom ≫ (q 1).hom := by
       rw [inr_desc_assoc, inr_desc_assoc, show (-d 3).hom = -(d 3).hom from rfl, comp_neg, neg_comp, neg_neg, show (q 0).hom ≫ (d 3).hom = (g 0).hom ≫ (q 1).hom from p1_h (gd 0).2]
      apply hom_ext'; exacts [hL, hR]))).choose_spec
    (p1_m (lift f.hom (-s.hom))) (p1_u (by simp [p1_n, comp_neg, neg_comp, show s.hom ≫ (q 1).hom = f.hom ≫ (d 3).hom from p1_h hs]))
   have fe : (p1_m (w.hom ≫ fst) ≫ e2.hom) ≫ c = f + p1_m (w.hom ≫ snd) ≫ q 0 := p1_u (by
    simp only [c, p1_o, assoc, e2.hom_inv_id_assoc]
    exact eq_add_of_sub_eq (by simpa [v1, comp_neg, sub_eq_add_neg] using
     (p1_bd w.hom (d 2).hom (-(q 0).hom)).symm.trans (by simpa using p1_g (· ≫ fst) (p1_h hw))))
   exact ⟨qF.app _ _, (aa M _).trans (((p1_g ((R 0).b.app _) fe).trans
    (p1_3 ((R 0).b.app _).hom f _)).trans ((p1_g (_ + ·) (p1_nc (R 0).hb M _)).trans (add_zero _)))⟩),
  fun n => (bx n).choose_spec⟩
end
end
end
section

open CategoryTheory

/-- Pillar I, Theorem 1: For every finite-dimensional algebra `A` over a field `k`, the coherent
functor category `T(A)` is an exact abelian full subcategory of `(mod-A)^op -> Ab` (closed under
zero, binary biproducts, kernels, and cokernels, carrying an abelian category structure whose
injective-dimension predicate coincides with `HasStableFunctorInjDimLE`), admits enough projectives
and enough injectives, realizes `uHom_A(-, X)` for every `X` in `mod-A` as a projective object
(indecomposable if and only if `X` is indecomposable non-projective, and injective if and only if
the projective cover of `X` is injective), and when `A` is representation-finite is equivalent to
the finite-dimensional right module category `mod-Lambda` of the stable Auslander algebra `Lambda =
uEnd_A(G)`. -/
theorem stableCoherentFunctor_abelian_structure (k A : Type) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] :
    (∃ inst : Abelian (StableCoherentFunctor k A),
      ∀ (F : StableCoherentFunctor k A) (d : ℕ),
        HasStableFunctorInjDimLE F d ↔ @HasInjectiveDimLE _ _ inst F d) ∧
    (∀ X : FDMod k A,
      (∃ F : StableCoherentFunctor k A, IsStableHomFunctor X F) ∧
      ∀ F : StableCoherentFunctor k A, IsStableHomFunctor X F →
        Projective F ∧
        (Limits.IsZero F ↔ Projective X.obj) ∧
        (IsIndecomposable X.obj → (IsIndecomposable F.obj ↔ ¬ Projective X.obj)) ∧
        (IsIndecomposable X.obj → ¬ Projective X.obj →
          ∀ (K P : FDMod k A) (ι : K ⟶ P) (π : P ⟶ X),
            IsProjectiveCoverSeq ι.hom π.hom → (Injective F ↔ Injective P.obj))) ∧
    (∀ F : StableCoherentFunctor k A,
      (∃ (P : StableCoherentFunctor k A) (p : P ⟶ F), Projective P ∧ Epi p) ∧
      (∃ (E : StableCoherentFunctor k A) (j : F ⟶ E), Injective E ∧ Mono j)) := by
  exact ⟨⟨p1_ab k A, p1_dm⟩, fun X => ⟨p1_sh X, fun _ h => ⟨p1_sp h, p1_s0 h, p1_si h,
   fun a b _ _ i p c => p1_sj a b h i p c⟩⟩,
   fun F => ⟨p1_ep F, let ⟨_, E, j, i, _, m⟩ := p1_ei F; ⟨E, j, i, m⟩⟩⟩

/-- Pillar I, Theorem 2: The covariant `Ext^1` functor `Z |-> Ext^1_A(-, Z)` induces a full,
faithful, and essentially surjective correspondence from the injectively stable category `omod-A`
onto the full subcategory of injective objects of `T(A)`: every `Z` in `mod-A` determines an
injective object `Ext^1_A(-, Z)` of `T(A)` (vanishing if and only if `Z` is injective, and
indecomposable if and only if `Z` is indecomposable non-injective), every morphism `f : Z_1 -> Z_2`
induces a unique morphism `Ext^1_A(-, f)` (vanishing if and only if `f` factors through an
injective module, and an isomorphism if and only if `f` is an injectively stable isomorphism), every
morphism between `Ext^1_A(-, Z_1)` and `Ext^1_A(-, Z_2)` lifts to a morphism `Z_1 -> Z_2`, and
every injective object of `T(A)` is isomorphic to `Ext^1_A(-, Z)` for some `Z` in `mod-A`. -/
theorem ext1Functor_injective_equivalence (k A : Type) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] :
    (∀ Z : FDMod k A,
      (∃ E : StableCoherentFunctor k A, IsExt1Functor Z E) ∧
      ∀ E : StableCoherentFunctor k A, IsExt1Functor Z E →
        Injective E ∧
        (Limits.IsZero E ↔ Injective Z.obj) ∧
        (IsIndecomposable Z.obj → (IsIndecomposable E.obj ↔ ¬ Injective Z.obj))) ∧
    (∀ {Z₁ Z₂ : FDMod k A} {E₁ E₂ : StableCoherentFunctor k A},
      IsExt1Functor Z₁ E₁ → IsExt1Functor Z₂ E₂ →
        (∀ f : Z₁ ⟶ Z₂, ∃ η : E₁ ⟶ E₂, IsExt1Map f η) ∧
        (∀ η : E₁ ⟶ E₂, ∃ f : Z₁ ⟶ Z₂, IsExt1Map f η) ∧
        ∀ (f : Z₁ ⟶ Z₂) (η : E₁ ⟶ E₂), IsExt1Map f η →
          (η = 0 ↔ FactorsThroughInjective f.hom) ∧
          (IsIso η ↔ IsInjectivelyStableIso f.hom) ∧
          ((∃ σ : E₂ ⟶ E₁, η ≫ σ ≫ η = η) ↔ IsInjectivelyStableVNR f.hom)) ∧
    (∀ E : StableCoherentFunctor k A, Injective E →
      ∃ (Z : FDMod k A) (E' : StableCoherentFunctor k A),
        IsExt1Functor Z E' ∧ Nonempty (E ≅ E')) := by
  refine ⟨fun Z => ⟨let ⟨E, h, _⟩ := p1_xe Z; ⟨E, h⟩, fun _ h => ⟨p1_xi h, p1_x0 h,
   fun i => p1_le i (p1_x0 h) fun _ => let ⟨R⟩ := p1_eo h; let ⟨g, s, _⟩ := p1_ee R; ⟨g, s⟩⟩⟩,
   fun a b => ?_, p1_xs⟩
  obtain ⟨R⟩ := p1_eo a; obtain ⟨T⟩ := p1_eo b
  refine ⟨fun f => let ⟨c, h⟩ := p1_eh R T f; ⟨c, p1_mp h⟩,
   fun c => let ⟨f, h⟩ := p1_en R T c; ⟨f, p1_mp h⟩,
   fun f c ⟨_, _, _, _, _, _, _, _, _, _, g, d, _, _, _, _, i, j, s, t, x, y, p, u, q, v, w⟩ => ?_⟩
  let m : p1_em ⟨_, _, _, _, _, _, _, i, s, p, u⟩ ⟨_, _, _, _, _, _, _, j, t, q, v⟩ f c := ⟨g, d, x, y, w⟩
  have z : ∀ {U V : FDMod k A} {G H} {P : p1_er U G} {Q : p1_er V H} {e r} {o l : G ⟶ H},
   p1_em P Q e o → p1_em P Q r l → (o = l ↔ FactorsThroughInjective (e - r).hom) :=
   fun a b => p1_8.symm.trans (p1_e0 (p1_es a b))
  exact ⟨p1_e0 m, ⟨fun _ => let ⟨r, h⟩ := p1_en _ _ (inv c)
    ⟨r.hom, (z (p1_ec m h) (p1_ed2 _)).mp (by simp), (z (p1_ec h m) (p1_ed2 _)).mp (by simp)⟩,
   fun ⟨r, e, o⟩ => let ⟨l, h⟩ := p1_eh _ _ (p1_m r)
    ⟨⟨l, (z (p1_ec m h) (p1_ed2 _)).mpr e, (z (p1_ec h m) (p1_ed2 _)).mpr o⟩⟩⟩,
   ⟨fun ⟨l, h⟩ => let ⟨r, e⟩ := p1_en _ _ l; ⟨r.hom, (z (p1_ec m (p1_ec e m)) m).mp h⟩,
    fun ⟨r, h⟩ => let ⟨l, e⟩ := p1_eh _ _ (p1_m r); ⟨l, (z (p1_ec m (p1_ec e m)) m).mpr h⟩⟩⟩

/-- Pillar I, Theorem 3: Every `X` in `mod-A` admits a projective cover short exact sequence `0 ->
Omega^1(X) -> P -> X -> 0` and an associated minimal Auslander-Reiten cosyzygy orbit `(Z, d)` with
`(Z^{3r}, Z^{3r+1}, Z^{3r+2}) = (Omega^{-r} Omega^1(X), Omega^{-r} P, Omega^{-r} X)`, inducing a
genuine exact Auslander-Reiten injective coresolution `0 -> uHom_A(-, X) -> I^0 -> I^1 -> ...` in
`T(A)` with `I^n = Ext^1_A(-, Z^n)` and `delta^n = Ext^1_A(-, d^n)`. -/
theorem auslanderReiten_injective_coresolution (k A : Type) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (X : FDMod k A) :
    (∃ (K P : FDMod k A) (ι : K ⟶ P) (π : P ⟶ X), IsProjectiveCoverSeq ι.hom π.hom) ∧
    ∀ (K P : FDMod k A) (ι : K ⟶ P) (π : P ⟶ X) (F : StableCoherentFunctor k A),
      IsProjectiveCoverSeq ι.hom π.hom → IsStableHomFunctor X F →
        (∃ (Z : ℕ → FDMod k A) (d : ∀ n : ℕ, Z n ⟶ Z (n + 1)),
          IsMinimalCosyzygyOrbit ι π Z d) ∧
        ∀ (Z : ℕ → FDMod k A) (d : ∀ n : ℕ, Z n ⟶ Z (n + 1)),
          IsMinimalCosyzygyOrbit ι π Z d →
            ∃ (I : ℕ → StableCoherentFunctor k A) (ε : F ⟶ I 0)
              (δ : ∀ n : ℕ, I n ⟶ I (n + 1)),
              IsARCoresolution F I ε δ Z d := by
  exact ⟨p1_pc X, fun _ _ i p F c h => ⟨p1_xo i p c, p1_xr i p F c h⟩⟩

end


section

open CategoryTheory

private structure p3_QData : Type 1 where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  fV : Fintype V
  dV : DecidableEq V
  fE : Fintype E
  dE : DecidableEq E

private instance p3_instFV (Q : p3_QData) : Fintype Q.V := Q.fV
private instance p3_instDV (Q : p3_QData) : DecidableEq Q.V := Q.dV
private instance p3_instFE (Q : p3_QData) : Fintype Q.E := Q.fE
private instance p3_instDE (Q : p3_QData) : DecidableEq Q.E := Q.dE

private instance p3_quiv (Q : p3_QData) : Quiver.{1} Q.V where
  Hom u v := ULift.{1} {e : Q.E // Q.src e = u ∧ Q.tgt e = v}

private instance p3_fArr (Q : p3_QData) (u v : Q.V) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv {e : Q.E // Q.src e = u ∧ Q.tgt e = v} Equiv.ulift.symm

private structure p3_RSZAlg (k : Type) (Q : p3_QData) : Type where
  fn : (Q.V ⊕ Q.E) → k

private lemma p3_RSZAlg_ext {k : Type} {Q : p3_QData} {x y : p3_RSZAlg k Q}
    (h : ∀ i, x.fn i = y.fn i) : x = y := by
  cases x; cases y; exact congrArg p3_RSZAlg.mk (funext h)

private instance p3_rszRing (k : Type) [Field k] (Q : p3_QData) : Ring (p3_RSZAlg k Q) where
  zero := ⟨0⟩
  one := ⟨fun i => Sum.casesOn i (fun _ => 1) (fun _ => 0)⟩
  add x y := ⟨x.fn + y.fn⟩
  neg x := ⟨-x.fn⟩
  sub x y := ⟨x.fn - y.fn⟩
  nsmul n x := ⟨n • x.fn⟩
  zsmul n x := ⟨n • x.fn⟩
  mul x y := ⟨fun i => Sum.casesOn i
    (fun v => x.fn (Sum.inl v) * y.fn (Sum.inl v))
    (fun e => x.fn (Sum.inl (Q.src e)) * y.fn (Sum.inr e) +
      x.fn (Sum.inr e) * y.fn (Sum.inl (Q.tgt e)))⟩
  add_assoc _ _ _ := p3_RSZAlg_ext fun _ => add_assoc _ _ _
  zero_add _ := p3_RSZAlg_ext fun _ => zero_add _
  add_zero _ := p3_RSZAlg_ext fun _ => add_zero _
  add_comm _ _ := p3_RSZAlg_ext fun _ => add_comm _ _
  neg_add_cancel _ := p3_RSZAlg_ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := p3_RSZAlg_ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := p3_RSZAlg_ext fun _ => zero_nsmul _
  nsmul_succ _ _ := p3_RSZAlg_ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := p3_RSZAlg_ext fun _ => SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := p3_RSZAlg_ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := p3_RSZAlg_ext fun _ => SubNegMonoid.zsmul_neg' _ _
  mul_assoc x y z := p3_RSZAlg_ext fun i => by
    cases i with
    | inl _ => exact mul_assoc _ _ _
    | inr e =>
      change (_ * _) * _ + (_ * _ + _ * _) * _ = _ * (_ * _ + _ * _) + _ * (_ * _); ring
  one_mul x := p3_RSZAlg_ext fun i => by
    cases i with | inl _ => exact one_mul _ | inr e => change 1 * _ + 0 * _ = _; ring
  mul_one x := p3_RSZAlg_ext fun i => by
    cases i with | inl _ => exact mul_one _ | inr e => change _ * 0 + _ * 1 = _; ring
  left_distrib x y z := p3_RSZAlg_ext fun i => by
    cases i with
    | inl _ => exact mul_add _ _ _
    | inr e =>
      change x.fn (Sum.inl (Q.src e)) * (y.fn (Sum.inr e) + z.fn (Sum.inr e)) +
          x.fn (Sum.inr e) * (y.fn (Sum.inl (Q.tgt e)) + z.fn (Sum.inl (Q.tgt e))) =
        (x.fn (Sum.inl (Q.src e)) * y.fn (Sum.inr e) +
          x.fn (Sum.inr e) * y.fn (Sum.inl (Q.tgt e))) +
        (x.fn (Sum.inl (Q.src e)) * z.fn (Sum.inr e) +
          x.fn (Sum.inr e) * z.fn (Sum.inl (Q.tgt e)))
      ring
  right_distrib x y z := p3_RSZAlg_ext fun i => by
    cases i with
    | inl _ => exact add_mul _ _ _
    | inr e =>
      change (x.fn (Sum.inl (Q.src e)) + y.fn (Sum.inl (Q.src e))) * z.fn (Sum.inr e) +
          (x.fn (Sum.inr e) + y.fn (Sum.inr e)) * z.fn (Sum.inl (Q.tgt e)) =
        (x.fn (Sum.inl (Q.src e)) * z.fn (Sum.inr e) +
          x.fn (Sum.inr e) * z.fn (Sum.inl (Q.tgt e))) +
        (y.fn (Sum.inl (Q.src e)) * z.fn (Sum.inr e) +
          y.fn (Sum.inr e) * z.fn (Sum.inl (Q.tgt e)))
      ring
  zero_mul _ := p3_RSZAlg_ext fun i => by
    cases i with | inl _ => exact zero_mul _ | inr _ => change 0 * _ + 0 * _ = 0; ring
  mul_zero _ := p3_RSZAlg_ext fun i => by
    cases i with | inl _ => exact mul_zero _ | inr _ => change _ * 0 + _ * 0 = 0; ring

private instance p3_rszAlgebra (k : Type) [Field k] (Q : p3_QData) :
    Algebra k (p3_RSZAlg k Q) where
  smul c x := ⟨c • x.fn⟩
  algebraMap :=
    { toFun := fun c => ⟨fun i => Sum.casesOn i (fun _ => c) (fun _ => 0)⟩
      map_one' := rfl
      map_mul' := fun _ _ => p3_RSZAlg_ext fun i => by
        cases i with | inl _ => rfl | inr _ => change (0 : k) = _ * 0 + 0 * _; ring
      map_zero' := p3_RSZAlg_ext fun i => by cases i <;> rfl
      map_add' := fun _ _ => p3_RSZAlg_ext fun i => by
        cases i with | inl _ => rfl | inr _ => exact (add_zero 0).symm }
  commutes' c x := p3_RSZAlg_ext fun i => by
    cases i with
    | inl _ => exact mul_comm _ _
    | inr e => change c * x.fn (Sum.inr e) + 0 * _ = _ * 0 + x.fn (Sum.inr e) * c; ring
  smul_def' c x := p3_RSZAlg_ext fun i => by
    cases i with
    | inl _ => rfl
    | inr e => change c * x.fn (Sum.inr e) = c * x.fn (Sum.inr e) + 0 * _; ring

private def p3_rszLinEquiv (k : Type) [Field k] (Q : p3_QData) :
    p3_RSZAlg k Q ≃ₗ[k] ((Q.V ⊕ Q.E) → k) :=
  { toFun := p3_RSZAlg.fn, invFun := p3_RSZAlg.mk,
    left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl,
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private instance p3_rszFinite (k : Type) [Field k] (Q : p3_QData) :
    Module.Finite k (p3_RSZAlg k Q) :=
  Module.Finite.equiv (p3_rszLinEquiv k Q).symm

private lemma p3_rsz_finrank (k : Type) [Field k] (Q : p3_QData) :
    Module.finrank k (p3_RSZAlg k Q) = Fintype.card Q.V + Fintype.card Q.E := by
  rw [(p3_rszLinEquiv k Q).finrank_eq, Module.finrank_pi, Fintype.card_sum]

private lemma p3_fn_sum {k : Type} {ι : Type*} [Field k] {Q : p3_QData} (s : Finset ι)
    (f : ι → p3_RSZAlg k Q) (i : Q.V ⊕ Q.E) : (∑ t ∈ s, f t).fn i = ∑ t ∈ s, (f t).fn i := by
  exact map_sum ((LinearMap.proj (R := k) i).comp (p3_rszLinEquiv k Q).toLinearMap) f s

private def p3_e (k : Type) [Field k] {Q : p3_QData} (v : Q.V) : p3_RSZAlg k Q :=
  ⟨fun i => if i = Sum.inl v then 1 else 0⟩

private def p3_arr (k : Type) [Field k] {Q : p3_QData} (e : Q.E) : p3_RSZAlg k Q :=
  ⟨fun i => if i = Sum.inr e then 1 else 0⟩

private lemma p3_e_mul_self {k : Type} [Field k] {Q : p3_QData} (v : Q.V) :
    p3_e k v * p3_e k v = p3_e k v := p3_RSZAlg_ext fun i => by
  cases i with
  | inl w => change _ * _ = _; simp only [p3_e, Sum.inl.injEq]; split_ifs <;> ring
  | inr _ => change _ * _ + _ * _ = _; simp [p3_e]

private lemma p3_e_mul_ne {k : Type} [Field k] {Q : p3_QData} {u v : Q.V} (h : u ≠ v) :
    p3_e k u * p3_e k v = 0 := p3_RSZAlg_ext fun i => by
  cases i with
  | inl w =>
    change _ * _ = (0 : k); simp only [p3_e, Sum.inl.injEq]
    split_ifs with h1 h2; · exact absurd (h1.symm.trans h2) h
    all_goals ring
  | inr _ => change _ * _ + _ * _ = (0 : k); simp [p3_e]

private lemma p3_sum_e {k : Type} [Field k] (Q : p3_QData) :
    (∑ v : Q.V, p3_e k v) = 1 := p3_RSZAlg_ext fun i => by
  rw [p3_fn_sum]; cases i <;> simp [p3_e] <;> rfl

private lemma p3_e_mul_arr {k : Type} [Field k] {Q : p3_QData} (e : Q.E) :
    p3_e k (Q.src e) * p3_arr k e = p3_arr k e := p3_RSZAlg_ext fun i => by
  cases i with
  | inl _ => change _ * _ = _; simp [p3_e, p3_arr]
  | inr e' =>
    change _ * _ + _ * _ = _
    simp only [p3_e, p3_arr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, zero_mul,
      add_zero]
    by_cases h : e' = e
    · subst h; simp
    · simp [h]

private lemma p3_arr_mul_e {k : Type} [Field k] {Q : p3_QData} (e : Q.E) :
    p3_arr k e * p3_e k (Q.tgt e) = p3_arr k e := p3_RSZAlg_ext fun i => by
  cases i with
  | inl _ => change _ * _ = _; simp [p3_e, p3_arr]
  | inr e' =>
    change _ * _ + _ * _ = _
    simp only [p3_e, p3_arr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, zero_mul,
      zero_add]
    by_cases h : e' = e
    · subst h; simp
    · simp [h]

private lemma p3_arr_mul_arr {k : Type} [Field k] {Q : p3_QData} (a b : Q.E) :
    p3_arr k a * p3_arr k b = 0 := p3_RSZAlg_ext fun i => by
  cases i <;> [change _ * _ = (0 : k); change _ * _ + _ * _ = (0 : k)] <;> simp [p3_arr]

private lemma p3_rsz_decomp {k : Type} [Field k] {Q : p3_QData} (x : p3_RSZAlg k Q) :
    x = (∑ v : Q.V, x.fn (Sum.inl v) • p3_e k v) + (∑ e : Q.E, x.fn (Sum.inr e) • p3_arr k e) :=
  p3_RSZAlg_ext fun i => by
    have hs : ∀ (c : k) (y : p3_RSZAlg k Q) j, (c • y).fn j = c * y.fn j := fun _ _ _ => rfl
    change x.fn i = (∑ v : Q.V, x.fn (Sum.inl v) • p3_e k v).fn i +
      (∑ e : Q.E, x.fn (Sum.inr e) • p3_arr k e).fn i
    cases i <;> simp [p3_fn_sum, hs, p3_e, p3_arr]

private lemma p3_rsz_admissible (k : Type) [Field k] (Q : p3_QData) :
    IsAdmissibleQuiverAlgebra k Q.V (p3_RSZAlg k Q) := by
  have hs : ∀ (c : k) (y : p3_RSZAlg k Q) j, (c • y).fn j = c * y.fn j := fun _ _ _ => rfl
  let af : ∀ {u v : Q.V}, (u ⟶ v) → p3_RSZAlg k Q := fun a => p3_arr k a.down.1
  have hge2 : ∀ {u v : Q.V} (p : Quiver.Path u v), 2 ≤ p.length →
      evalQuiverPath (p3_e k) af p = 0 := by
    intro u v p hp
    cases p with
    | nil => cases hp
    | cons q a =>
      cases q with
      | nil => exact absurd hp (by simp)
      | cons r b =>
        change (_ * p3_arr k b.down.1) * p3_arr k a.down.1 = 0
        rw [mul_assoc, p3_arr_mul_arr, mul_zero]
  refine ⟨p3_e k, af, p3_e_mul_self, fun _ _ => p3_e_mul_ne, p3_sum_e Q,
    fun a => ⟨by rcases a with ⟨e, rfl, _⟩; exact p3_e_mul_arr e,
      by rcases a with ⟨e, _, rfl⟩; exact p3_arr_mul_e e⟩,
    eq_top_iff.mpr fun x _ => ?_, ⟨2, le_rfl, hge2⟩, fun c₀ c₁ hmem => ?_⟩
  · rw [p3_rsz_decomp x]
    refine Submodule.add_mem _
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨v, v, .nil, rfl⟩))
      (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Q.src e, Q.tgt e,
          Quiver.Path.nil.cons (ULift.up ⟨e, rfl, rfl⟩), p3_e_mul_arr e⟩))
  · have hbot : Submodule.span k {x : p3_RSZAlg k Q | ∃ (u v : Q.V) (p : Quiver.Path u v),
        2 ≤ p.length ∧ evalQuiverPath (p3_e k) af p = x} = ⊥ :=
      Submodule.span_eq_bot.mpr fun _ ⟨_, _, p, hp, h⟩ => h ▸ hge2 p hp
    rw [hbot, Submodule.mem_bot] at hmem
    refine ⟨fun v => ?_, fun b => ?_⟩
    · have hv : (∑ u, c₀ u • p3_e k u).fn (Sum.inl v) +
          (∑ a : Σ u v : Q.V, u ⟶ v, c₁ a • af a.2.2).fn (Sum.inl v) = 0 :=
        congrArg (fun z : p3_RSZAlg k Q => z.fn (Sum.inl v)) hmem
      simp only [af, p3_fn_sum, hs, p3_e, p3_arr, Sum.inl.injEq, reduceCtorEq, ite_false,
        mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one] at hv
      rwa [Finset.sum_ite_eq, if_pos (Finset.mem_univ v)] at hv
    · have hb : (∑ u, c₀ u • p3_e k u).fn (Sum.inr b.2.2.down.1) +
          (∑ a : Σ u v : Q.V, u ⟶ v, c₁ a • af a.2.2).fn (Sum.inr b.2.2.down.1) = 0 :=
        congrArg (fun z : p3_RSZAlg k Q => z.fn (Sum.inr b.2.2.down.1)) hmem
      simp only [af, p3_fn_sum, hs, p3_e, reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero,
        zero_add] at hb
      rw [Finset.sum_eq_single b] at hb
      · simpa [p3_arr] using hb
      · intro a _ hab
        have hne : b.2.2.down.1 ≠ a.2.2.down.1 := fun heq => hab <| by
          rcases a with ⟨ua, va, ⟨ea, ha1, ha2⟩⟩
          rcases b with ⟨ub, vb, ⟨eb, hb1, hb2⟩⟩
          dsimp at heq; subst heq; subst ha1; subst ha2; subst hb1; subst hb2; rfl
        simp [p3_arr, hne]
      · exact fun h => absurd (Finset.mem_univ b) h

private def p3_radI (k : Type) [Field k] (Q : p3_QData) : Ideal (p3_RSZAlg k Q) where
  carrier := {x | ∀ v : Q.V, x.fn (Sum.inl v) = 0}
  add_mem' {a b} ha hb v := by
    change a.fn (Sum.inl v) + b.fn (Sum.inl v) = 0; rw [ha v, hb v, add_zero]
  zero_mem' _ := rfl
  smul_mem' r {x} hx v := by change r.fn (Sum.inl v) * x.fn (Sum.inl v) = 0; rw [hx v, mul_zero]

private lemma p3_radI_mul_right {k : Type} [Field k] {Q : p3_QData} {x : p3_RSZAlg k Q}
    (hx : x ∈ p3_radI k Q) (y : p3_RSZAlg k Q) : x * y ∈ p3_radI k Q :=
  fun v => by change x.fn (Sum.inl v) * _ = 0; rw [hx v, zero_mul]

private lemma p3_radI_mul_zero {k : Type} [Field k] {Q : p3_QData} {x y : p3_RSZAlg k Q}
    (hx : x ∈ p3_radI k Q) (hy : y ∈ p3_radI k Q) : x * y = 0 :=
  p3_RSZAlg_ext fun i => by
    cases i with
    | inl v => change x.fn (Sum.inl v) * _ = 0; rw [hx v, zero_mul]
    | inr e =>
      change x.fn (Sum.inl (Q.src e)) * _ + _ * y.fn (Sum.inl (Q.tgt e)) = 0
      rw [hx, hy]; ring

private lemma p3_mem_jacobson_iff {R : Type*} [Ring R] {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (x * y + 1) := by
  have h1 : ∀ a : R, a ∈ Ring.jacobson R ↔ ∀ y, ∃ z, z * (y * a + 1) = 1 := fun a => by
    rw [Ring.jacobson_eq_sInf_isMaximal, show {I : Ideal R | I.IsMaximal} =
      {I : Ideal R | (⊥ : Ideal R) ≤ I ∧ I.IsMaximal} from
      Set.ext fun _ => ⟨fun hI => ⟨bot_le, hI⟩, fun hI => hI.2⟩, ← Ideal.jacobson,
      Ideal.mem_jacobson_iff]
    exact forall_congr' fun _ => exists_congr fun _ => by
      rw [Submodule.mem_bot, sub_eq_zero, mul_add, mul_one, mul_assoc]
  refine ⟨fun hx y => ?_, fun hx => (h1 x).mpr fun y => ?_⟩
  · have hxy : x * y ∈ Ring.jacobson R := Ideal.mul_mem_right y _ hx
    rcases (h1 _).mp hxy 1 with ⟨z, hz⟩; rw [one_mul] at hz
    rcases (h1 _).mp hxy (-z) with ⟨w, hw⟩
    have hze : -z * (x * y) + 1 = z := by
      rw [neg_mul, eq_sub_of_add_eq (by rwa [mul_add, mul_one] at hz : z * (x * y) + z = 1)]; abel
    rw [hze] at hw
    have hwe : w = x * y + 1 := by
      calc w = w * (z * (x * y + 1)) := by rw [hz, mul_one]
        _ = x * y + 1 := by rw [← mul_assoc, hw, one_mul]
    exact isUnit_iff_exists.mpr ⟨z, hwe ▸ hw, hz⟩
  · rcases isUnit_iff_exists.mp (hx y) with ⟨u, _, hu2⟩
    refine ⟨1 - y * u * x, ?_⟩
    have hux : u * (x * y) = 1 - u := eq_sub_of_add_eq (by rwa [mul_add, mul_one] at hu2)
    have h2 : y * u * x * (y * x) = y * ((1 - u) * x) := by
      rw [← hux]; simp only [mul_assoc]
    rw [sub_mul, one_mul, mul_add, mul_one, h2, sub_mul, one_mul, mul_sub, ← mul_assoc y u x]
    abel

private lemma p3_rsz_jacobson_eq (k : Type) [Field k] (Q : p3_QData) :
    Ring.jacobson (p3_RSZAlg k Q) = p3_radI k Q := by
  ext x; rw [p3_mem_jacobson_iff]
  refine ⟨fun hx v => ?_, fun hx y => ?_⟩
  · by_contra hne
    rcases hx ((-(x.fn (Sum.inl v))⁻¹) • p3_e k v) with ⟨u, hu⟩
    have h1 : (x * ((-(x.fn (Sum.inl v))⁻¹) • p3_e k v) + 1).fn (Sum.inl v) = 0 := by
      change x.fn (Sum.inl v) * (-(x.fn (Sum.inl v))⁻¹ * (p3_e k v).fn (Sum.inl v)) + 1 = 0
      simp [p3_e, mul_neg, mul_inv_cancel₀ hne]
    have h2 : u.val.fn (Sum.inl v) * u.inv.fn (Sum.inl v) = 1 :=
      congrArg (fun z : p3_RSZAlg k Q => z.fn (Sum.inl v)) u.val_inv
    rw [hu, h1, zero_mul] at h2; exact zero_ne_one h2
  · set z := x * y
    have hz := p3_radI_mul_zero (p3_radI_mul_right hx y) (p3_radI_mul_right hx y)
    refine ⟨⟨z + 1, 1 - z, ?_, ?_⟩, rfl⟩
    · rw [add_mul, one_mul, mul_sub, mul_one, hz, sub_zero, add_sub_cancel]
    · rw [sub_mul, one_mul, mul_add, mul_one, hz, zero_add]; abel

private lemma p3_rsz_isRSZ (k : Type) [Field k] (Q : p3_QData) :
    IsRadicalSquareZero (p3_RSZAlg k Q) := fun _ _ hx hy => by
  rw [p3_rsz_jacobson_eq] at hx hy; exact p3_radI_mul_zero hx hy

private structure p3_DualRight (k A : Type) [Field k] [Ring A] [Algebra k A] : Type where
  val : A →ₗ[k] k

private instance p3_dualRightAddGrp (k A : Type) [Field k] [Ring A] [Algebra k A] :
    AddCommGroup (p3_DualRight k A) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg p3_DualRight.mk (add_assoc _ _ _)
  zero_add _ := congrArg p3_DualRight.mk (zero_add _)
  add_zero _ := congrArg p3_DualRight.mk (add_zero _)
  add_comm _ _ := congrArg p3_DualRight.mk (add_comm _ _)
  neg_add_cancel _ := congrArg p3_DualRight.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg p3_DualRight.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg p3_DualRight.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg p3_DualRight.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg p3_DualRight.mk (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := congrArg p3_DualRight.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg p3_DualRight.mk (SubNegMonoid.zsmul_neg' _ _)

private instance p3_dualRightMod (k A : Type) [Field k] [Ring A] [Algebra k A] :
    Module Aᵐᵒᵖ (p3_DualRight k A) where
  smul r φ := ⟨φ.val.comp (LinearMap.mulLeft k r.unop)⟩
  one_smul φ := by cases φ; exact congrArg p3_DualRight.mk (LinearMap.ext fun _ => by simp)
  mul_smul _ _ φ := by
    cases φ; exact congrArg p3_DualRight.mk (LinearMap.ext fun a => congrArg _ (mul_assoc _ _ a))
  smul_zero _ := congrArg p3_DualRight.mk (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := congrArg p3_DualRight.mk (LinearMap.ext fun _ => rfl)
  add_smul r s φ := congrArg p3_DualRight.mk (LinearMap.ext fun a => by
    change φ.val ((r.unop + s.unop) * a) = φ.val (r.unop * a) + φ.val (s.unop * a)
    rw [add_mul, map_add])
  zero_smul _ := congrArg p3_DualRight.mk (LinearMap.ext fun _ => by change _ = (0 : k); simp)

private lemma p3_linear_extend {k X Y Z : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (g : X →ₗ[k] Y) (hg : Function.Injective g) (f : X →ₗ[k] Z) :
    ∃ h : Y →ₗ[k] Z, h.comp g = f := by
  rcases (LinearMap.range g).exists_isCompl with ⟨C, hC⟩
  let e := LinearEquiv.ofInjective g hg
  refine ⟨f.comp (e.symm.toLinearMap.comp ((LinearMap.range g).projectionOnto C hC)),
    LinearMap.ext fun x => ?_⟩
  change f (e.symm (((LinearMap.range g).projectionOnto C hC) (g x))) = f x
  rw [show (LinearMap.range g).projectionOnto C hC (g x) = e x from
    Submodule.projectionOnto_apply_left hC (e x), e.symm_apply_apply]

private lemma p3_dualRight_injective (k A : Type) [Field k] [Ring A] [Algebra k A] :
    Injective (ModuleCat.of Aᵐᵒᵖ (p3_DualRight k A)) where
  factors {X Y} f g hg := by
    rw [ModuleCat.mono_iff_injective] at hg
    let _ : Module k X := Module.compHom X (algebraMap k Aᵐᵒᵖ)
    let _ : Module k Y := Module.compHom Y (algebraMap k Aᵐᵒᵖ)
    let gk : X →ₗ[k] Y :=
      ⟨⟨g.hom, map_add g.hom⟩, fun c x => map_smul g.hom (algebraMap k Aᵐᵒᵖ c) x⟩
    let fk : X →ₗ[k] k :=
      ⟨⟨fun x => (f.hom x).val 1, fun x y => by rw [map_add]; rfl⟩, fun c x => by
        have h := congrArg (fun z : p3_DualRight k A => z.val 1)
          (map_smul f.hom (algebraMap k Aᵐᵒᵖ c) x)
        refine h.trans ?_
        change (f.hom x).val (algebraMap k A c * 1) = c * (f.hom x).val 1
        rw [mul_one, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]⟩
    obtain ⟨hk, hgk⟩ := p3_linear_extend gk hg fk
    refine ⟨ModuleCat.ofHom
      { toFun := fun y => ⟨
          { toFun := fun a => hk (MulOpposite.op a • y)
            map_add' := fun a b => by rw [MulOpposite.op_add, add_smul, map_add]
            map_smul' := fun c a => by
              have hc : MulOpposite.op (c • a) • y =
                  algebraMap k Aᵐᵒᵖ c • (MulOpposite.op a • y) := by
                rw [← mul_smul, Algebra.smul_def, Algebra.commutes, MulOpposite.op_mul]; rfl
              rw [hc]; exact map_smul hk c _ }⟩
        map_add' := fun _ _ => congrArg p3_DualRight.mk (LinearMap.ext fun _ => by
          simp [smul_add, map_add])
        map_smul' := fun r y => congrArg p3_DualRight.mk (LinearMap.ext fun a => by
          change hk (MulOpposite.op a • (r • y)) = hk (MulOpposite.op (r.unop * a) • y)
          rw [← mul_smul]; rfl) },
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg p3_DualRight.mk (LinearMap.ext fun a => ?_))⟩
    change hk (MulOpposite.op a • g.hom x) = (f.hom x).val a
    rw [← map_smul g.hom]
    have h1 : hk (g.hom (MulOpposite.op a • x)) = (f.hom (MulOpposite.op a • x)).val 1 :=
      LinearMap.congr_fun hgk (MulOpposite.op a • x)
    rw [h1, map_smul f.hom]; exact congrArg (f.hom x).val (mul_one a)

private lemma p3_injective_of_retract {C : Type*} [Category C] {X Y : C} [Injective Y]
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) : Injective X where
  factors f g _ :=
    let ⟨h, hh⟩ := Injective.factors (f ≫ i) g
    ⟨h ≫ r, by rw [← Category.assoc, hh, Category.assoc, hir, Category.comp_id]⟩

private lemma p3_projective_of_retract {C : Type*} [Category C] {X Y : C} [Projective Y]
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) : Projective X where
  factors f e _ :=
    let ⟨h, hh⟩ := Projective.factors (r ≫ f) e
    ⟨i ≫ h, by rw [Category.assoc, hh, ← Category.assoc, hir, Category.id_comp]⟩

private lemma p3_injective_pi {R : Type} [Ring R] (n : ℕ) (M : ModuleCat.{0} R) [Injective M] :
    Injective (ModuleCat.of R (Fin n → M)) where
  factors f g _ := by
    choose hi hhi using fun i : Fin n =>
      Injective.factors (f ≫ ModuleCat.ofHom (LinearMap.proj i)) g
    exact ⟨ModuleCat.ofHom (LinearMap.pi fun i => (hi i).hom),
      ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
        congrArg (fun u => u.hom x) (hhi i))⟩

private lemma p3_frobenius_proj_injective {k A : Type} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (lam : A →ₗ[k] k) (hlam : ∀ y : A, y ≠ 0 → ∃ a : A, lam (y * a) ≠ 0)
    (P : FDMod k A) (hP : Projective P.obj) : Injective P.obj := by
  let phi : A →ₗ[Aᵐᵒᵖ] p3_DualRight k A :=
    { toFun := fun y => ⟨lam.comp (LinearMap.mulLeft k y)⟩
      map_add' := fun _ _ => congrArg p3_DualRight.mk (LinearMap.ext fun _ => by simp [add_mul])
      map_smul' := fun r y => congrArg p3_DualRight.mk (LinearMap.ext fun a =>
        congrArg lam (mul_assoc y r.unop a)) }
  have hinj : Function.Injective phi := fun y₁ y₂ h => by
    by_contra hne
    rcases hlam (y₁ - y₂) (sub_ne_zero.mpr hne) with ⟨a, ha⟩
    exact ha (congrArg (fun z : p3_DualRight k A => z.val a)
      (show phi (y₁ - y₂) = 0 by rw [map_sub, h, sub_self]))
  let phik : A →ₗ[k] (A →ₗ[k] k) :=
    ⟨⟨fun y => (phi y).val, fun _ _ => LinearMap.ext fun _ => by simp [phi, add_mul]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [phi]⟩
  have hsk : Function.Surjective phik :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := A)).symm).mp
      fun _ _ h => hinj (congrArg p3_DualRight.mk h)
  let eA := LinearEquiv.ofBijective phi
    ⟨hinj, fun z => let ⟨y, hy⟩ := hsk z.val; ⟨y, congrArg p3_DualRight.mk hy⟩⟩
  have := p3_dualRight_injective k A
  have : Injective (ModuleCat.of Aᵐᵒᵖ A) :=
    p3_injective_of_retract (ModuleCat.ofHom eA.toLinearMap) (ModuleCat.ofHom eA.symm.toLinearMap)
      (ModuleCat.hom_ext (LinearMap.ext eA.symm_apply_apply))
  let _ : Module k P.obj := Module.compHom P.obj (algebraMap k Aᵐᵒᵖ)
  have : Module.Finite k P.obj := P.property
  let b := Module.finBasis k P.obj
  let n := Module.finrank k P.obj
  let q : ModuleCat.of Aᵐᵒᵖ (Fin n → A) ⟶ P.obj := ModuleCat.ofHom
    { toFun := fun f => ∑ i : Fin n, MulOpposite.op (f i) • b i
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [← mul_smul]; rfl }
  have : Epi q := (ModuleCat.epi_iff_surjective q).mpr fun x =>
    ⟨fun i => algebraMap k A (b.repr x i), b.sum_repr x⟩
  have := p3_injective_pi n (ModuleCat.of Aᵐᵒᵖ A)
  rcases hP.1 (𝟙 P.obj) q with ⟨s, hs⟩
  exact p3_injective_of_retract s q hs

private lemma p3_soc_smul {k : Type} [Field k] {Q : p3_QData}
    {M : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} {v : Q.V} {z : M}
    (hzv : MulOpposite.op (p3_e k v) • z = z)
    (hzr : ∀ r ∈ p3_radI k Q, MulOpposite.op r • z = 0) (r : (p3_RSZAlg k Q)ᵐᵒᵖ) :
    r • z = algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ (r.unop.fn (Sum.inl v)) • z := by
  let A := p3_RSZAlg k Q
  let c := r.unop.fn (Sum.inl v)
  have h1 : p3_e k v * (r.unop - algebraMap k A c) ∈ p3_radI k Q := fun w => by
    change (p3_e k v).fn (Sum.inl w) * (r.unop.fn (Sum.inl w) - c) = 0
    simp only [p3_e, Sum.inl.injEq]; split_ifs with hw <;> [subst hw; skip] <;> ring
  calc r • z = r • (MulOpposite.op (p3_e k v) • z) := by rw [hzv]
    _ = MulOpposite.op (p3_e k v * r.unop) • z := by rw [← mul_smul]; rfl
    _ = MulOpposite.op (p3_e k v * (r.unop - algebraMap k A c) +
          algebraMap k A c * p3_e k v) • z := by
        rw [mul_sub, Algebra.commutes, sub_add_cancel]
    _ = algebraMap k Aᵐᵒᵖ c • z := by
        rw [MulOpposite.op_add, add_smul, hzr _ h1, zero_add, Algebra.commutes,
          MulOpposite.op_mul, mul_smul, hzv]; rfl

private lemma p3_inj_preimage_arrow {k : Type} [Field k] {Q : p3_QData}
    {M : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} (hM : Injective M) (e : Q.E) (z : M)
    (hzv : MulOpposite.op (p3_e k (Q.tgt e)) • z = z)
    (hzr : ∀ r ∈ p3_radI k Q, MulOpposite.op r • z = 0) :
    ∃ w : M, MulOpposite.op (p3_arr k e) • w = z := by
  let A := p3_RSZAlg k Q
  let S : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {p3_arr k e}
  have hmem : ∀ s ∈ S, s = s.fn (Sum.inr e) • p3_arr k e := fun s hs =>
    Submodule.span_induction (p := fun s _ => s = s.fn (Sum.inr e) • p3_arr k e)
      (mem := fun _ h => by rw [Set.mem_singleton_iff.mp h]; simp [p3_arr])
      (zero := (zero_smul k _).symm)
      (add := fun x y _ _ hx hy => by
        change x + y = (x.fn _ + y.fn _) • _; rw [add_smul, ← hx, ← hy])
      (smul := fun r x _ hx => p3_RSZAlg_ext fun i => by
        have hsm : ∀ (c : k) (y : A) j, (c • y).fn j = c * y.fn j := fun _ _ _ => rfl
        have hmul_l : ∀ (a b : A) v, (a * b).fn (Sum.inl v) =
            a.fn (Sum.inl v) * b.fn (Sum.inl v) := fun _ _ _ => rfl
        have hmul_r : ∀ (a b : A) d, (a * b).fn (Sum.inr d) =
            a.fn (Sum.inl (Q.src d)) * b.fn (Sum.inr d) +
              a.fn (Sum.inr d) * b.fn (Sum.inl (Q.tgt d)) := fun _ _ _ => rfl
        change (x * r.unop).fn i = ((x * r.unop).fn (Sum.inr e) • p3_arr k e).fn i
        rw [hx]
        cases i with
        | inl v => simp [hmul_l, hmul_r, hsm, p3_arr]
        | inr e' =>
          simp only [hmul_r, hsm, p3_arr, Sum.inr.injEq, reduceCtorEq, ite_false, ite_true]
          split_ifs with h <;> [subst h; skip] <;> ring) hs
  let f : ModuleCat.of Aᵐᵒᵖ S ⟶ M := ModuleCat.ofHom
    { toFun := fun s => algebraMap k Aᵐᵒᵖ (s.1.fn (Sum.inr e)) • z
      map_add' := fun s₁ s₂ => by
        change algebraMap k Aᵐᵒᵖ (s₁.1.fn _ + s₂.1.fn _) • z = _; rw [map_add, add_smul]
      map_smul' := fun r s => by
        have hs0 : s.1.fn (Sum.inl (Q.src e)) = 0 := by
          rw [hmem s.1 s.2]; change _ * (p3_arr k e).fn _ = 0; simp [p3_arr]
        change algebraMap k Aᵐᵒᵖ (s.1.fn (Sum.inl (Q.src e)) * _ +
            s.1.fn (Sum.inr e) * r.unop.fn (Sum.inl (Q.tgt e))) • z =
          r • (algebraMap k Aᵐᵒᵖ (s.1.fn (Sum.inr e)) • z)
        rw [hs0, zero_mul, zero_add, map_mul, mul_smul, ← p3_soc_smul hzv hzr r,
          ← mul_smul, Algebra.commutes, mul_smul] }
  let g : ModuleCat.of Aᵐᵒᵖ S ⟶ ModuleCat.of Aᵐᵒᵖ A := ModuleCat.ofHom S.subtype
  have : Mono g := (ModuleCat.mono_iff_injective g).mpr Subtype.val_injective
  rcases hM.1 f g with ⟨h, hh⟩
  have ha : p3_arr k e ∈ S := Submodule.subset_span rfl
  refine ⟨h.hom 1, ?_⟩
  rw [← map_smul h.hom, show MulOpposite.op (p3_arr k e) • (1 : A) = g.hom ⟨p3_arr k e, ha⟩ from
    one_mul _]
  simpa [f, p3_arr] using congrArg (fun t => t.hom ⟨p3_arr k e, ha⟩) hh

private def p3_radSub (k : Type) [Field k] (Q : p3_QData)
    (N : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ) : Submodule (p3_RSZAlg k Q)ᵐᵒᵖ N :=
  let _ : Module k N := Module.compHom N (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ)
  let S : Submodule k N := Submodule.span k
    {y | ∃ (m : N) (j : p3_RSZAlg k Q), j ∈ p3_radI k Q ∧ y = MulOpposite.op j • m}
  { carrier := S.carrier, add_mem' := S.add_mem', zero_mem' := S.zero_mem',
    smul_mem' := fun r _ hx => Submodule.span_induction (p := fun x _ => r • x ∈ S)
      (mem := fun _ h => by
        rcases h with ⟨m, j, hj, rfl⟩
        exact Submodule.subset_span
          ⟨m, j * r.unop, p3_radI_mul_right hj r.unop, by rw [MulOpposite.op_mul, mul_smul]; rfl⟩)
      (zero := by change r • (0 : N) ∈ S; rw [smul_zero]; exact S.zero_mem)
      (add := fun _ _ _ _ a b => by rw [smul_add]; exact S.add_mem a b)
      (smul := fun c a _ ha => by
        change r • (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ c • a) ∈ S
        have h1 : r * algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ c =
            algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ c * r := (Algebra.commutes c r).symm
        rw [← mul_smul, h1, mul_smul]; exact S.smul_mem c ha) hx }

private lemma p3_radSub_kill {k : Type} [Field k] {Q : p3_QData}
    {N : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} {x : N} (hx : x ∈ p3_radSub k Q N)
    {j : p3_RSZAlg k Q} (hj : j ∈ p3_radI k Q) : MulOpposite.op j • x = 0 := by
  let _ : Module k N := Module.compHom N (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ)
  refine Submodule.span_induction (p := fun x _ => MulOpposite.op j • x = 0)
    (mem := fun _ h => by
      rcases h with ⟨m, j', hj', rfl⟩
      rw [← mul_smul, ← MulOpposite.op_mul, p3_radI_mul_zero hj' hj,
        MulOpposite.op_zero, zero_smul])
    (zero := smul_zero _)
    (add := fun _ _ _ _ a b => by rw [smul_add, a, b, add_zero])
    (smul := fun c a _ ha => by
      change MulOpposite.op j • (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ c • a) = 0
      rw [← mul_smul, ← Algebra.commutes, mul_smul, ha, smul_zero]) hx

private lemma p3_map_radSub {k : Type} [Field k] {Q : p3_QData}
    {N₁ N₂ : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} (f : N₁ →ₗ[(p3_RSZAlg k Q)ᵐᵒᵖ] N₂) {x : N₁}
    (hx : x ∈ p3_radSub k Q N₁) : f x ∈ p3_radSub k Q N₂ := by
  let _ : Module k N₁ := Module.compHom N₁ (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ)
  let _ : Module k N₂ := Module.compHom N₂ (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ)
  refine Submodule.span_induction (p := fun x _ => f x ∈ p3_radSub k Q N₂)
    (mem := fun _ h => by
      rcases h with ⟨m, j, hj, rfl⟩
      rw [map_smul]; exact Submodule.subset_span ⟨f m, j, hj, rfl⟩)
    (zero := by rw [map_zero]; exact (p3_radSub k Q N₂).zero_mem)
    (add := fun _ _ _ _ a b => by rw [map_add]; exact (p3_radSub k Q N₂).add_mem a b)
    (smul := fun c a _ ha => by
      change f (algebraMap k (p3_RSZAlg k Q)ᵐᵒᵖ c • a) ∈ p3_radSub k Q N₂
      rw [f.map_smul]; exact (p3_radSub k Q N₂).smul_mem _ ha) hx

private lemma p3_top_isCompl {k : Type} [Field k] {Q : p3_QData}
    {N : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ}
    (L : Submodule (p3_RSZAlg k Q)ᵐᵒᵖ (N ⧸ p3_radSub k Q N)) :
    ∃ D : Submodule (p3_RSZAlg k Q)ᵐᵒᵖ (N ⧸ p3_radSub k Q N), IsCompl L D := by
  let A := p3_RSZAlg k Q
  let T := N ⧸ p3_radSub k Q N
  let _ : Module k T := Module.compHom T (algebraMap k Aᵐᵒᵖ)
  have hact : ∀ (r : Aᵐᵒᵖ) (z : T),
      r • z = ∑ v : Q.V, (r.unop.fn (Sum.inl v)) • (MulOpposite.op (p3_e k v) • z) := fun r z => by
    rcases Quotient.exists_rep z with ⟨m, rfl⟩
    have hm : r.unop - ∑ v : Q.V, r.unop.fn (Sum.inl v) • p3_e k v ∈ p3_radI k Q := fun w => by
      change r.unop.fn (Sum.inl w) - (∑ v, r.unop.fn (Sum.inl v) • p3_e k v).fn (Sum.inl w) = 0
      simp [p3_fn_sum, show ∀ (c : k) (y : A) j, (c • y).fn j = c * y.fn j from fun _ _ _ => rfl,
        p3_e]
    have h0 : (p3_radSub k Q N).mkQ
        (MulOpposite.op (r.unop - ∑ v, r.unop.fn (Sum.inl v) • p3_e k v) • m) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      let _ : Module k N := Module.compHom N (algebraMap k Aᵐᵒᵖ)
      exact Submodule.subset_span ⟨m, _, hm, rfl⟩
    rw [MulOpposite.op_sub, sub_smul, map_sub, sub_eq_zero] at h0
    change (p3_radSub k Q N).mkQ (MulOpposite.op r.unop • m) = _
    have hop : MulOpposite.op (∑ v, r.unop.fn (Sum.inl v) • p3_e k v) =
        ∑ v, MulOpposite.op (r.unop.fn (Sum.inl v) • p3_e k v) :=
      map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _
    rw [h0, hop, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, Algebra.commutes, MulOpposite.op_mul, mul_smul]; rfl
  let Lk : Submodule k T :=
    { carrier := L.carrier, add_mem' := L.add_mem', zero_mem' := L.zero_mem',
      smul_mem' := fun c _ hx => L.smul_mem (algebraMap k Aᵐᵒᵖ c) hx }
  let pe : Q.V → (T →ₗ[k] T) := fun v =>
    { toFun := fun z => MulOpposite.op (p3_e k v) • z
      map_add' := smul_add _
      map_smul' := fun c z => by
        change MulOpposite.op (p3_e k v) • (algebraMap k Aᵐᵒᵖ c • z) = _
        rw [← mul_smul, ← Algebra.commutes, mul_smul]; rfl }
  choose Cv hCv using fun v : Q.V => (Lk ⊓ LinearMap.range (pe v)).exists_isCompl
  let Dv : Q.V → Submodule k T := fun v => Cv v ⊓ LinearMap.range (pe v)
  let Dk : Submodule k T := ⨆ v : Q.V, Dv v
  have hsum : ∀ z : T, z = ∑ v : Q.V, pe v z := fun z => by
    change z = ∑ v, MulOpposite.op (p3_e k v) • z
    have hop : (∑ v : Q.V, MulOpposite.op (p3_e k v)) = MulOpposite.op (∑ v, p3_e k v) :=
      (map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _).symm
    rw [← Finset.sum_smul, hop, p3_sum_e Q, MulOpposite.op_one, one_smul]
  have hpei : ∀ (v : Q.V) (y : T), pe v (pe v y) = pe v y := fun v y => by
    change MulOpposite.op (p3_e k v) • (MulOpposite.op (p3_e k v) • y) =
      MulOpposite.op (p3_e k v) • y
    rw [← mul_smul, ← MulOpposite.op_mul, p3_e_mul_self]
  have hpen : ∀ {u v : Q.V}, u ≠ v → ∀ y : T, pe v (pe u y) = 0 := by
    intro u v huv y
    change MulOpposite.op (p3_e k v) • (MulOpposite.op (p3_e k u) • y) = 0
    rw [← mul_smul, ← MulOpposite.op_mul, p3_e_mul_ne huv, MulOpposite.op_zero, zero_smul]
  let D : Submodule Aᵐᵒᵖ T :=
    { carrier := Dk.carrier, add_mem' := Dk.add_mem', zero_mem' := Dk.zero_mem',
      smul_mem' := fun r z hz => by
        change r • z ∈ Dk; change z ∈ Dk at hz; rw [hact r z]
        refine Dk.sum_mem fun v _ => Dk.smul_mem _ ?_
        have hz' : z ∈ Submodule.span k (⋃ u, (Dv u : Set T)) := by
          rwa [← Submodule.iSup_eq_span]
        exact Submodule.span_induction (p := fun x _ => pe v x ∈ Dk)
          (mem := fun _ hx => by
            rcases Set.mem_iUnion.mp hx with ⟨u, hxu⟩
            rcases hxu.2 with ⟨y, rfl⟩
            by_cases huv : u = v
            · subst huv; rw [hpei]; exact Submodule.mem_iSup_of_mem u hxu
            · rw [hpen huv]; exact Dk.zero_mem)
          (zero := by rw [map_zero]; exact Dk.zero_mem)
          (add := fun _ _ _ _ a b => by rw [map_add]; exact Dk.add_mem a b)
          (smul := fun c _ _ a => by rw [map_smul]; exact Dk.smul_mem c a) hz' }
  refine ⟨D, IsCompl.of_eq ?_ ?_⟩
  · rw [eq_bot_iff]; rintro z ⟨hzL, hzD⟩
    have hz' : z ∈ Submodule.span k (⋃ u, (Dv u : Set T)) := by
      rw [← Submodule.iSup_eq_span]; exact hzD
    rw [hsum z]; refine Finset.sum_eq_zero fun v _ => ?_
    have hpC : pe v z ∈ Cv v := Submodule.span_induction (p := fun x _ => pe v x ∈ Cv v)
      (mem := fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨u, hxc, y, rfl⟩
        by_cases huv : u = v
        · subst huv; rwa [hpei]
        · rw [hpen huv]; exact (Cv v).zero_mem)
      (zero := by rw [map_zero]; exact (Cv v).zero_mem)
      (add := fun _ _ _ _ a b => by rw [map_add]; exact (Cv v).add_mem a b)
      (smul := fun c _ _ a => by rw [map_smul]; exact (Cv v).smul_mem c a) hz'
    have hm : pe v z ∈ (Lk ⊓ LinearMap.range (pe v)) ⊓ Cv v := ⟨⟨L.smul_mem _ hzL, z, rfl⟩, hpC⟩
    rwa [(hCv v).inf_eq_bot, Submodule.mem_bot] at hm
  · rw [eq_top_iff]; intro z _
    rw [hsum z]; refine Submodule.sum_mem _ fun v _ => ?_
    have hm : pe v z ∈ (Lk ⊓ LinearMap.range (pe v)) ⊔ Cv v := by
      rw [(hCv v).sup_eq_top]; exact Submodule.mem_top
    rcases (Submodule.mem_sup.mp hm) with ⟨a, ha, b, hb, hab⟩
    rcases ha.2 with ⟨w, hw⟩
    have hb' : b ∈ Dv v :=
      ⟨hb, ⟨z - w, by rw [map_sub, ← hab, ← hw, add_sub_cancel_left]⟩⟩
    rw [← hab]
    exact Submodule.mem_sup.mpr ⟨a, ha.1, b, Submodule.mem_iSup_of_mem v hb', rfl⟩

private lemma p3_isCompl_vnr {R X Y : Type} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y)
    {C : Submodule R X} (hC : IsCompl (LinearMap.ker f) C)
    {D : Submodule R Y} (hD : IsCompl (LinearMap.range f) D) :
    ∃ r : Y →ₗ[R] X, f.comp (r.comp f) = f ∧ (r.comp f).comp (r.comp f) = r.comp f := by
  let pC := C.projectionOnto (LinearMap.ker f) hC.symm
  let pR := (LinearMap.range f).projectionOnto D hD
  have hsub : ∀ x : X, f (pC x).1 = f x := fun x => by
    have h1 := Submodule.projection_add_projection_eq_self hC x
    have hk : x - (pC x).1 ∈ LinearMap.ker f := by
      rw [show x - (pC x).1 = ((LinearMap.ker f).projectionOnto C hC x).1 from
        (eq_sub_of_add_eq h1).symm]
      exact Subtype.prop _
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact hk)).symm
  let fC : C →ₗ[R] LinearMap.range f :=
    ⟨⟨fun c => ⟨f c.1, c.1, rfl⟩, fun a b => Subtype.ext (map_add f a.1 b.1)⟩,
      fun s a => Subtype.ext (map_smul f s a.1)⟩
  let eC := LinearEquiv.ofBijective fC
    ⟨fun a b hab => Subtype.ext <| sub_eq_zero.mp <| (Submodule.mem_bot R).mp <|
      hC.inf_eq_bot ▸ (⟨show f (a.1 - b.1) = 0 by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hab,
        C.sub_mem a.2 b.2⟩ : a.1 - b.1 ∈ LinearMap.ker f ⊓ C),
     fun ⟨_, x, rfl⟩ => ⟨pC x, Subtype.ext (hsub x)⟩⟩
  let r : Y →ₗ[R] X := C.subtype.comp (eC.symm.toLinearMap.comp pR)
  have hrf : ∀ x : X, r (f x) = (pC x).1 := fun x => by
    change (eC.symm (pR (f x))).1 = (pC x).1
    rw [show pR (f x) = eC (pC x) from by
      rw [← hsub x]; exact Submodule.projectionOnto_apply_of_mem_left hD ⟨(pC x).1, rfl⟩,
      eC.symm_apply_apply]
  exact ⟨r, LinearMap.ext fun x => by change f (r (f x)) = f x; rw [hrf, hsub],
    LinearMap.ext fun x => by
      change r (f (r (f x))) = r (f x)
      rw [hrf, hrf, Submodule.projectionOnto_apply_left hC.symm (pC x)]⟩

private lemma p3_idempotent_lift_sq_zero {R : Type*} [Ring R] (g : R)
    (hn : (g * g - g) * (g * g - g) = 0) :
    (g + (g * g - g) - (g * (g * g - g) + g * (g * g - g))) *
      (g + (g * g - g) - (g * (g * g - g) + g * (g * g - g))) =
      g + (g * g - g) - (g * (g * g - g) + g * (g * g - g)) := by
  set n := g * g - g
  have hg2 : g * g = g + n := (sub_add_cancel (g * g) g).symm.trans (add_comm n g)
  have hng : n * g = g * n := by simp [n, sub_mul, mul_sub, mul_assoc]
  have hggn : g * (g * n) = g * n := by rw [← mul_assoc, hg2, add_mul, hn, add_zero]
  have hgng : (g * n) * g = g * n := by rw [mul_assoc, hng, hggn]
  have hngn : n * (g * n) = 0 := by rw [← mul_assoc, hng, mul_assoc, hn, mul_zero]
  have hgnn : (g * n) * n = 0 := by rw [mul_assoc, hn, mul_zero]
  have hgngn : (g * n) * (g * n) = 0 := by rw [mul_assoc g n, hngn, mul_zero]
  simp only [sub_mul, add_mul, mul_sub, mul_add, hn, hng, hg2, hggn, hgng, hngn, hgnn, hgngn]
  abel

private lemma p3_rsz_pd_one_proj {k : Type} [Field k] {Q : p3_QData}
    (hout : ∀ v : Q.V, ∃ e : Q.E, Q.src e = v)
    {P₁ F M : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} (hP₁ : Projective P₁) (hF : Projective F)
    (f : P₁ ⟶ F) (ε : F ⟶ M) (h₀ : f ≫ ε = 0) (hf : Mono f) (hε : Epi ε)
    (hex : (ShortComplex.mk f ε h₀).Exact) : Projective M := by
  let A := p3_RSZAlg k Q
  let mkQ := (p3_radSub k Q P₁).mkQ
  let fbar := Submodule.mapQ (p3_radSub k Q P₁) (p3_radSub k Q F) f.hom
    fun _ => p3_map_radSub f.hom
  rcases p3_top_isCompl (LinearMap.ker fbar) with ⟨C, hC⟩
  rcases p3_top_isCompl (LinearMap.range fbar) with ⟨D, hD⟩
  rcases p3_isCompl_vnr fbar hC hD with ⟨rbar, hfrf, hrfrf⟩
  have : Epi (ModuleCat.ofHom mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  rcases hF.1 (ModuleCat.ofHom (rbar.comp (p3_radSub k Q F).mkQ)) (ModuleCat.ofHom mkQ) with
    ⟨r, hr⟩
  let g : P₁ →ₗ[Aᵐᵒᵖ] P₁ := (f ≫ r).hom
  have hgb : ∀ q, mkQ (g q) = rbar (fbar (mkQ q)) := fun q =>
    congrArg (fun t => t.hom (f.hom q)) hr
  have hkill : ∀ u : P₁ →ₗ[Aᵐᵒᵖ] P₁, (∀ q, u q ∈ p3_radSub k Q P₁) → u * u = 0 := fun u hu =>
    LinearMap.ext fun q => by
      change u (u q) = 0
      let _ : Module k P₁ := Module.compHom P₁ (algebraMap k Aᵐᵒᵖ)
      exact Submodule.span_induction (p := fun x _ => u x = 0)
        (mem := fun _ h => by
          rcases h with ⟨m, j, hj, rfl⟩; rw [map_smul, p3_radSub_kill (hu m) hj])
        (zero := map_zero u) (add := fun _ _ _ _ a b => by rw [map_add, a, b, add_zero])
        (smul := fun c a _ ha => by
          change u (algebraMap k Aᵐᵒᵖ c • a) = 0; rw [map_smul, ha, smul_zero]) (hu q)
  let n := g * g - g
  have hnm : ∀ q, n q ∈ p3_radSub k Q P₁ := fun q => by
    rw [← Submodule.Quotient.mk_eq_zero]
    change mkQ (g (g q)) - mkQ (g q) = 0
    rw [hgb, hgb]; exact sub_eq_zero.mpr (LinearMap.congr_fun hrfrf (mkQ q))
  let e : P₁ →ₗ[Aᵐᵒᵖ] P₁ := g + n - (g * n + g * n)
  have he_idem : e * e = e := p3_idempotent_lift_sq_zero g (hkill n hnm)
  have heb : ∀ q, mkQ (e q) = mkQ (g q) := fun q => by
    change mkQ (g q + n q - ((g * n) q + (g * n) q)) = mkQ (g q)
    have hn0 : mkQ (n q) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hnm q)
    have hgn0 : mkQ ((g * n) q) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (p3_map_radSub g (hnm q))
    rw [map_sub, map_add, map_add, hn0, hgn0, add_zero, add_zero, sub_zero]
  have he1 : e = 1 := by
    let Q₀ := LinearMap.range (1 - e)
    have : Module.Projective Aᵐᵒᵖ P₁ := (IsProjective.iff_projective P₁).mpr hP₁
    have hQ₀p : Module.Projective Aᵐᵒᵖ Q₀ :=
      Module.Projective.of_split Q₀.subtype (1 - e).rangeRestrict <| LinearMap.ext
        fun ⟨_, q, rfl⟩ => Subtype.ext <| LinearMap.congr_fun
          (show (1 - e) * (1 - e) = 1 - e by
            rw [sub_mul, one_mul, mul_sub, mul_one, he_idem, sub_self, sub_zero]) q
    rcases Module.projective_def.mp hQ₀p with ⟨sec, hsec⟩
    have hall : ∀ (q s : Q₀) (v : Q.V), (sec q s).unop.fn (Sum.inl v) = 0 := fun q s v => by
      by_contra hne
      rcases hout v with ⟨a, ha⟩
      have hqa : MulOpposite.op (p3_arr k a) • q ≠ 0 := fun h0 => hne <| by
        have hs := congrArg (fun z => (sec z s).unop.fn (Sum.inr a)) h0
        rw [map_smul, map_zero] at hs
        change (sec q s).unop.fn (Sum.inl (Q.src a)) * (p3_arr k a).fn (Sum.inr a) +
          (sec q s).unop.fn (Sum.inr a) * (p3_arr k a).fn (Sum.inl (Q.tgt a)) = 0 at hs
        rw [ha] at hs; simpa [p3_arr] using hs
      have heq : e q.1 = 0 := by
        rcases q.2 with ⟨x, hx⟩; rw [← hx]
        exact LinearMap.congr_fun
          (show e * (1 - e) = 0 by rw [mul_sub, mul_one, he_idem, sub_self]) x
      have hfq : f.hom q.1 ∈ p3_radSub k Q F := by
        rw [← Submodule.Quotient.mk_eq_zero]; change fbar (mkQ q.1) = 0
        rw [← LinearMap.congr_fun hfrf (mkQ q.1)]; change fbar (rbar (fbar (mkQ q.1))) = 0
        rw [← hgb q.1, ← heb q.1, heq, map_zero, map_zero]
      exact hqa <| Subtype.ext <| (ModuleCat.mono_iff_injective f).mp hf <| by
        change f.hom (MulOpposite.op (p3_arr k a) • q.1) = f.hom 0
        rw [map_smul, map_zero, p3_radSub_kill hfq fun _ => by simp [p3_arr]]
    have hqrad : ∀ q : Q₀, q ∈ p3_radSub k Q (ModuleCat.of Aᵐᵒᵖ Q₀) := fun q => by
      rw [← hsec q, Finsupp.linearCombination_apply]
      refine (p3_radSub k Q (ModuleCat.of Aᵐᵒᵖ Q₀)).sum_mem fun s _ => ?_
      let _ : Module k (ModuleCat.of Aᵐᵒᵖ Q₀) := Module.compHom _ (algebraMap k Aᵐᵒᵖ)
      exact Submodule.subset_span ⟨s, (sec q s).unop, hall q s, rfl⟩
    refine LinearMap.ext fun q => (sub_eq_zero.mp ?_).symm
    let q₀ : ModuleCat.of Aᵐᵒᵖ Q₀ := ⟨(1 - e) q, q, rfl⟩
    suffices hq₀ : q₀ = 0 from congrArg Subtype.val hq₀
    let _ : Module k (ModuleCat.of Aᵐᵒᵖ Q₀) := Module.compHom _ (algebraMap k Aᵐᵒᵖ)
    exact Submodule.span_induction (p := fun x _ => x = 0)
      (mem := fun _ h => by
        rcases h with ⟨m, j, hj, rfl⟩; exact p3_radSub_kill (hqrad m) hj) (zero := rfl)
      (add := fun _ _ _ _ a b => by rw [a, b, add_zero])
      (smul := fun _ _ _ ha => by rw [ha, smul_zero]) (hqrad q₀)
  have hsq : (g - 1) * (g - 1) = 0 := hkill (g - 1) fun q => by
    rw [← Submodule.Quotient.mk_eq_zero]; change mkQ (g q) - mkQ q = 0
    rw [← heb q, he1]; exact sub_self _
  let r' : F ⟶ P₁ := r ≫ ModuleCat.ofHom (1 + 1 - g)
  have hfr' : f ≫ r' = 𝟙 P₁ := ModuleCat.hom_ext <| LinearMap.ext fun q => by
    change ((1 + 1 - g) * g) q = q
    have h1 : 1 - (1 + 1 - g) * g = (g - 1) * (g - 1) := by
      simp only [sub_mul, add_mul, mul_sub, one_mul, mul_one]; abel
    rw [(sub_eq_zero.mp (h1.trans hsq)).symm]; rfl
  let pF : F →ₗ[Aᵐᵒᵖ] F := LinearMap.id - f.hom.comp r'.hom
  have hker : LinearMap.ker ε.hom ≤ LinearMap.ker pF := fun y hy => by
    rcases (ShortComplex.moduleCat_exact_iff _).mp hex y hy with ⟨q, rfl⟩
    change f.hom q - f.hom ((f ≫ r').hom q) = 0; rw [hfr']; exact sub_self _
  let eM := LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker ε.hom) ε.hom le_rfl)
    ⟨fun a b h => sub_eq_zero.mp <| by
      have h0 : Submodule.liftQ _ ε.hom le_rfl (a - b) = 0 := by rw [map_sub, h, sub_self]
      rcases Quotient.exists_rep (a - b) with ⟨y, hy⟩
      rw [← hy]; exact (Submodule.Quotient.mk_eq_zero _).mpr (by rwa [← hy] at h0),
     fun m => let ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective ε).mp hε m
      ⟨Submodule.Quotient.mk y, hy⟩⟩
  let secM := (Submodule.liftQ (LinearMap.ker ε.hom) pF hker).comp eM.symm.toLinearMap
  have := hF
  refine p3_projective_of_retract (ModuleCat.ofHom secM) ε
    (ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  rcases (ModuleCat.epi_iff_surjective ε).mp hε m with ⟨y, rfl⟩
  have hy : eM.symm (ε.hom y) = Submodule.Quotient.mk y :=
    eM.injective (by rw [eM.apply_symm_apply]; rfl)
  change ε.hom (secM (ε.hom y)) = ε.hom y
  simp only [secM, LinearMap.comp_apply, LinearEquiv.coe_coe, hy, Submodule.liftQ_apply, pF,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  rw [show ε.hom (f.hom (r'.hom y)) = (f ≫ ε).hom (r'.hom y) from rfl, h₀]; exact sub_zero _

private lemma p3_rsz_zero_bigFinDim {k : Type} [Field k] {Q : p3_QData}
    (hout : ∀ v : Q.V, ∃ e : Q.E, Q.src e = v) : HasZeroRightBigFinDim (p3_RSZAlg k Q) := by
  suffices hall : ∀ (d : ℕ) (M : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ),
      HasProjectiveDimLE M d → Projective M from fun M ⟨d, hd⟩ => hall d M hd
  intro d; induction d with
  | zero =>
    rintro M ⟨P, ε, δ, h₀, _, hP, hzero, hε, hex, _⟩
    have hd0 : δ 0 = 0 := (hzero 1 Nat.zero_lt_one).eq_of_src _ _
    have hex' := (ShortComplex.moduleCat_exact_iff _).mp hex
    have : Mono ε := (ModuleCat.mono_iff_injective ε).mpr fun x y hxy => by
      rcases hex' (x - y) (by rw [map_sub, hxy, sub_self]) with ⟨z, hz⟩
      exact sub_eq_zero.mp (hz.symm.trans (show (δ 0).hom z = 0 by rw [hd0]; rfl))
    have : IsIso ε := isIso_of_mono_of_epi ε
    have := hP 0
    exact p3_projective_of_retract (inv ε) ε (IsIso.inv_hom_id ε)
  | succ d ih =>
    rintro M ⟨P, ε, δ, h₀, hδ, hP, hzero, hε, hex₀, hex⟩
    let Ksub := LinearMap.ker ε.hom
    let K := ModuleCat.of (p3_RSZAlg k Q)ᵐᵒᵖ Ksub
    let ι : K ⟶ P 0 := ModuleCat.ofHom Ksub.subtype
    let ε' : P 1 ⟶ K := ModuleCat.ofHom
      ⟨⟨fun x => ⟨(δ 0).hom x, show ε.hom ((δ 0).hom x) = 0 from
          congrArg (fun t : P 1 ⟶ M => t.hom x) h₀⟩,
        fun a b => Subtype.ext (map_add (δ 0).hom a b)⟩,
        fun r a => Subtype.ext (map_smul (δ 0).hom r a)⟩
    have hKd : HasProjectiveDimLE K d :=
      ⟨fun n => P (n + 1), ε', fun n => δ (n + 1),
       ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (congrArg (fun t => t.hom x) (hδ 0))),
       fun n => hδ (n + 1), fun n => hP (n + 1),
       fun n hn => hzero (n + 1) (Nat.succ_lt_succ hn),
       (ModuleCat.epi_iff_surjective ε').mpr fun ⟨y, hy⟩ =>
         let ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex₀ y hy; ⟨x, Subtype.ext hx⟩,
       (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
         (ShortComplex.moduleCat_exact_iff _).mp (hex 0) x (congrArg Subtype.val hx),
       fun n => hex (n + 1)⟩
    have hι : ι ≫ ε = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.2)
    exact p3_rsz_pd_one_proj hout (ih K hKd) (hP 0) ι ε hι
      ((ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective) hε
      ((ShortComplex.moduleCat_exact_iff _).mpr fun y hy => ⟨⟨y, hy⟩, rfl⟩)

private lemma p3_rsz_id_one_inj {k : Type} [Field k] {Q : p3_QData}
    (hin : ∀ v : Q.V, ∃ e : Q.E, Q.tgt e = v)
    {M E₀ E₁ : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ} (hE₀ : Injective E₀) (hE₁ : Injective E₁)
    (ε : M ⟶ E₀) (p : E₀ ⟶ E₁) (h₀ : ε ≫ p = 0) (hε : Mono ε) (hp : Epi p)
    (hex : (ShortComplex.mk ε p h₀).Exact) : Injective M := by
  let A := p3_RSZAlg k Q
  let K : Submodule Aᵐᵒᵖ E₀ := LinearMap.ker p.hom
  let T : Set (Submodule Aᵐᵒᵖ E₀) :=
    {H | K ≤ H ∧ ∀ W : Submodule Aᵐᵒᵖ E₀, W ≤ H → K ⊓ W = ⊥ → W = ⊥}
  obtain ⟨H, _, hHmax⟩ := zorn_le_nonempty₀ T (fun c hc hch s₀ hs₀ =>
    ⟨sSup c, ⟨le_trans (hc hs₀).1 (le_sSup hs₀), fun W hW hKW => eq_bot_iff.mpr fun w hw => by
      rcases (Submodule.mem_sSup_of_directed ⟨s₀, hs₀⟩ hch.directedOn).mp (hW hw) with ⟨H, hH, hwH⟩
      have h0 := (hc hH).2 (W ⊓ H) inf_le_right
        (eq_bot_iff.mpr (le_trans (inf_le_inf_left K inf_le_left) (le_of_eq hKW)))
      have hm : w ∈ W ⊓ H := ⟨hw, hwH⟩
      rwa [h0, Submodule.mem_bot] at hm⟩, fun _ => le_sSup⟩) K
    ⟨le_rfl, fun W hW h => by rwa [inf_eq_right.mpr hW] at h⟩
  have hHT : H ∈ T := hHmax.prop
  let S : Set (Submodule Aᵐᵒᵖ E₀) := {L | H ⊓ L = ⊥}
  obtain ⟨L, _, hLmax⟩ := zorn_le_nonempty₀ S (fun c hc hch s₀ hs₀ =>
    ⟨sSup c, eq_bot_iff.mpr fun x ⟨hxH, hxs⟩ => by
      rcases (Submodule.mem_sSup_of_directed ⟨s₀, hs₀⟩ hch.directedOn).mp hxs with ⟨L, hL, hxL⟩
      have hm : x ∈ H ⊓ L := ⟨hxH, hxL⟩
      rwa [hc hL, Submodule.mem_bot] at hm, fun _ => le_sSup⟩) ⊥ (inf_bot_eq H)
  let phi : ModuleCat.of Aᵐᵒᵖ H ⟶ ModuleCat.of Aᵐᵒᵖ (E₀ ⧸ L) :=
    ModuleCat.ofHom (L.mkQ.comp H.subtype)
  have : Mono phi := (ModuleCat.mono_iff_injective phi).mpr fun a b hab => by
    have hs : (a - b).1 ∈ H ⊓ L := ⟨(a - b).2, (Submodule.Quotient.mk_eq_zero L).mp
      (show L.mkQ a.1 - L.mkQ b.1 = 0 from sub_eq_zero.mpr hab)⟩
    rw [show H ⊓ L = ⊥ from hLmax.prop, Submodule.mem_bot] at hs
    exact sub_eq_zero.mp (Subtype.ext hs)
  rcases hE₀.1 (ModuleCat.ofHom H.subtype) phi with ⟨psi, hpsi⟩
  have hpa : ∀ h : H, psi.hom (L.mkQ h.1) = h.1 := fun h => congrArg (fun t => t.hom h) hpsi
  let H' : Submodule Aᵐᵒᵖ E₀ := LinearMap.range psi.hom
  have hHH' : H ≤ H' := fun x hx => ⟨L.mkQ x, hpa ⟨x, hx⟩⟩
  have hH'T : H' ∈ T := ⟨le_trans hHT.1 hHH', fun W hW hKW => by
    by_contra hWne
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨w, hwW, hw0⟩
    rcases hW hwW with ⟨q, rfl⟩
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    have hxL : x ∉ L := fun hx => hw0 (by
      change psi.hom (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero])
    have hnot : H ⊓ (L ⊔ Submodule.span Aᵐᵒᵖ {x}) ≠ ⊥ := fun hm =>
      hxL (hLmax.eq_of_le hm le_sup_left ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hnot with ⟨y, ⟨hyH, hyLx⟩, hy0⟩
    rcases Submodule.mem_sup.mp hyLx with ⟨l, hl, _, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    have h1 := hpa ⟨l + r • x, hyH⟩
    rw [map_add, Submodule.mkQ_apply L l, (Submodule.Quotient.mk_eq_zero L).mpr hl, zero_add,
      map_smul, map_smul] at h1
    have hyW : l + r • x ∈ H ⊓ W :=
      ⟨hyH, (show r • psi.hom (L.mkQ x) = l + r • x from h1) ▸ W.smul_mem r hwW⟩
    have hHW : H ⊓ W = ⊥ := hHT.2 (H ⊓ W) inf_le_left
      (eq_bot_iff.mpr (le_trans (inf_le_inf_left K inf_le_right) (le_of_eq hKW)))
    exact hy0 ((Submodule.mem_bot _).mp (hHW ▸ hyW))⟩
  have hH'eq : H' = H := le_antisymm (hHmax.le_of_ge hH'T hHH') hHH'
  let retH : E₀ →ₗ[Aᵐᵒᵖ] H :=
    ⟨⟨fun x => ⟨psi.hom (L.mkQ x), hH'eq ▸ (⟨L.mkQ x, rfl⟩ : psi.hom (L.mkQ x) ∈ H')⟩,
      fun _ _ => Subtype.ext (by change psi.hom _ = psi.hom _ + psi.hom _; simp)⟩,
      fun r _ => Subtype.ext (by change psi.hom _ = r • psi.hom _; simp)⟩
  have hretH : ∀ h : H, retH h.1 = h := fun h => Subtype.ext (hpa h)
  have := hE₀
  have hHinj : Injective (ModuleCat.of Aᵐᵒᵖ H) :=
    p3_injective_of_retract (ModuleCat.ofHom H.subtype) (ModuleCat.ofHom retH)
      (ModuleCat.hom_ext (LinearMap.ext hretH))
  have hKH : K = H := le_antisymm hHT.1 <| by
    by_contra hnot
    have hex_h : ∃ h : H, p.hom h.1 ≠ 0 := by
      by_contra hall; exact hnot fun x hx => not_not.mp fun h => hall ⟨⟨x, hx⟩, h⟩
    rcases hex_h with ⟨h₀', hh₀'⟩
    let E₁' : Submodule Aᵐᵒᵖ E₁ := Submodule.map p.hom H
    let pH : E₀ →ₗ[Aᵐᵒᵖ] E₁' :=
      ⟨⟨fun x => ⟨p.hom (retH x).1, (retH x).1, (retH x).2, rfl⟩,
        fun _ _ => Subtype.ext (by simp only [map_add, Submodule.coe_add])⟩,
        fun _ _ => Subtype.ext (by simp only [map_smul, Submodule.coe_smul, RingHom.id_apply])⟩
    have hKpH : K ≤ LinearMap.ker pH := fun x hx => Subtype.ext <| by
      change p.hom (retH x).1 = 0; rw [hretH ⟨x, hHT.1 hx⟩]; exact hx
    let eE := LinearEquiv.ofBijective (Submodule.liftQ K p.hom le_rfl)
      ⟨fun a b h => sub_eq_zero.mp <| by
        have h0 : Submodule.liftQ K p.hom le_rfl (a - b) = 0 := by rw [map_sub, h, sub_self]
        rcases Quotient.exists_rep (a - b) with ⟨x, hx⟩
        rw [← hx]; exact (Submodule.Quotient.mk_eq_zero K).mpr (by rwa [← hx] at h0),
       fun y => let ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective p).mp hp y
        ⟨Submodule.Quotient.mk x, hx⟩⟩
    have := hE₁
    have hE₁'inj : Injective (ModuleCat.of Aᵐᵒᵖ E₁') :=
      p3_injective_of_retract (ModuleCat.ofHom E₁'.subtype)
        (ModuleCat.ofHom ((Submodule.liftQ K pH hKpH).comp eE.symm.toLinearMap))
        (ModuleCat.hom_ext (LinearMap.ext fun ⟨_, x, hxH, rfl⟩ => Subtype.ext <| by
          have hx : eE.symm (p.hom x) = Submodule.Quotient.mk x :=
            eE.injective (by rw [eE.apply_symm_apply]; rfl)
          change (Submodule.liftQ K pH hKpH (eE.symm (p.hom x))).1 = p.hom x
          rw [hx, Submodule.liftQ_apply]; change p.hom (retH x).1 = p.hom x
          rw [hretH ⟨x, hxH⟩]))
    let z₀ : ModuleCat.of Aᵐᵒᵖ E₁' := ⟨p.hom h₀'.1, h₀'.1, h₀'.2, rfl⟩
    have hsoc : ∃ z₁ : ModuleCat.of Aᵐᵒᵖ E₁', z₁ ≠ 0 ∧
        ∀ r ∈ p3_radI k Q, MulOpposite.op r • z₁ = 0 := by
      by_cases hs : ∀ r ∈ p3_radI k Q, MulOpposite.op r • z₀ = 0
      · exact ⟨z₀, fun h => hh₀' (congrArg Subtype.val h), hs⟩
      · rcases not_forall.mp hs with ⟨r₀, hr₀⟩
        rcases Classical.not_imp.mp hr₀ with ⟨hr₀m, hrne⟩
        exact ⟨MulOpposite.op r₀ • z₀, hrne, fun r hr => by
          rw [← mul_smul, ← MulOpposite.op_mul, p3_radI_mul_zero hr₀m hr,
            MulOpposite.op_zero, zero_smul]⟩
    rcases hsoc with ⟨z₁, hz₁, hz₁s⟩
    have hex_v : ∃ v : Q.V, MulOpposite.op (p3_e k v) • z₁ ≠ 0 := by
      by_contra hall; refine hz₁ ?_
      have hop : MulOpposite.op (∑ v : Q.V, p3_e k v) = ∑ v, MulOpposite.op (p3_e k v) :=
        map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _
      rw [← one_smul Aᵐᵒᵖ z₁, ← MulOpposite.op_one, ← p3_sum_e Q, hop, Finset.sum_smul]
      exact Finset.sum_eq_zero fun v _ => not_not.mp fun h => hall ⟨v, h⟩
    rcases hex_v with ⟨v, hv⟩
    let z : ModuleCat.of Aᵐᵒᵖ E₁' := MulOpposite.op (p3_e k v) • z₁
    rcases hin v with ⟨a, rfl⟩
    rcases p3_inj_preimage_arrow hE₁'inj a z
      (by change MulOpposite.op (p3_e k _) • (MulOpposite.op (p3_e k _) • z₁) = _
          rw [← mul_smul, ← MulOpposite.op_mul, p3_e_mul_self])
      (fun r hr => by
        change MulOpposite.op r • (MulOpposite.op (p3_e k _) • z₁) = 0
        rw [← mul_smul, ← MulOpposite.op_mul]; exact hz₁s _ ((p3_radI k Q).mul_mem_left _ hr))
      with ⟨w, hw⟩
    rcases w.2 with ⟨y, hyH, hpy⟩
    let ya : E₀ := MulOpposite.op (p3_arr k a) • y
    have hyaK : ya ∉ K := fun hk => hv (Subtype.ext ((show p.hom ya = z.1 by
      rw [map_smul, hpy]; exact congrArg Subtype.val hw).symm.trans hk))
    have hyav : MulOpposite.op (p3_e k (Q.tgt a)) • ya = ya := by
      simp only [ya, ← mul_smul, ← MulOpposite.op_mul, p3_arr_mul_e]
    have hyas : ∀ r ∈ p3_radI k Q, MulOpposite.op r • ya = 0 := fun r hr => by
      have ha_rad : p3_arr k a ∈ p3_radI k Q := fun _ => by simp [p3_arr]
      rw [show MulOpposite.op r • ya = MulOpposite.op (p3_arr k a * r) • y by
        simp only [ya, ← mul_smul, ← MulOpposite.op_mul],
        p3_radI_mul_zero ha_rad hr, MulOpposite.op_zero, zero_smul]
    let W := Submodule.span Aᵐᵒᵖ {ya}
    have hKW : K ⊓ W = ⊥ := eq_bot_iff.mpr fun t ⟨htK, htW⟩ => by
      rcases Submodule.mem_span_singleton.mp htW with ⟨r, rfl⟩
      rw [p3_soc_smul (M := E₀) hyav hyas r] at htK ⊢
      by_cases hc : r.unop.fn (Sum.inl (Q.tgt a)) = 0
      · simp [hc]
      · exfalso; apply hyaK
        have h1 := K.smul_mem (algebraMap k Aᵐᵒᵖ (r.unop.fn (Sum.inl (Q.tgt a)))⁻¹) htK
        rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at h1
    have hW0 : W = ⊥ :=
      hHT.2 W ((Submodule.span_singleton_le_iff_mem ya H).mpr (H.smul_mem _ hyH)) hKW
    have hya0 : ya ∈ (⊥ : Submodule Aᵐᵒᵖ E₀) := hW0 ▸ (Submodule.subset_span rfl : ya ∈ W)
    exact hyaK (((Submodule.mem_bot _).mp hya0).symm ▸ K.zero_mem)
  have : Injective (ModuleCat.of Aᵐᵒᵖ K) := hKH.symm ▸ hHinj
  let eqMK := LinearEquiv.ofBijective
    (⟨⟨fun m => ⟨ε.hom m, show p.hom (ε.hom m) = 0 from congrArg (fun t : M ⟶ E₁ => t.hom m) h₀⟩,
      fun a b => Subtype.ext (map_add ε.hom a b)⟩,
      fun r a => Subtype.ext (map_smul ε.hom r a)⟩ : M →ₗ[Aᵐᵒᵖ] K)
    ⟨fun _ _ h => (ModuleCat.mono_iff_injective ε).mp hε (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => let ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex y hy
      ⟨m, Subtype.ext hm⟩⟩
  exact p3_injective_of_retract (ModuleCat.ofHom eqMK.toLinearMap)
    (ModuleCat.ofHom eqMK.symm.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext eqMK.symm_apply_apply))

private lemma p3_rsz_inf_injDim {k : Type} [Field k] {Q : p3_QData}
    (hin : ∀ v : Q.V, ∃ e : Q.E, Q.tgt e = v)
    (M : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ) (hM : ¬ Injective M) :
    ¬ ∃ n : ℕ, HasInjectiveDimLE M n := by
  suffices hall : ∀ (d : ℕ) (N : ModuleCat.{0} (p3_RSZAlg k Q)ᵐᵒᵖ),
      HasInjectiveDimLE N d → Injective N from fun ⟨n, hn⟩ => hM (hall n M hn)
  intro d; induction d with
  | zero =>
    rintro N ⟨E, ε, δ, h₀, _, hE, hzero, hε, hex, _⟩
    have hd0 : δ 0 = 0 := (hzero 1 Nat.zero_lt_one).eq_of_tgt _ _
    have hex' := (ShortComplex.moduleCat_exact_iff _).mp hex
    have : Epi ε := (ModuleCat.epi_iff_surjective ε).mpr fun y =>
      hex' y (show (δ 0).hom y = 0 by rw [hd0]; rfl)
    have : IsIso ε := isIso_of_mono_of_epi ε
    have := hE 0
    exact p3_injective_of_retract ε (inv ε) (IsIso.hom_inv_id ε)
  | succ d ih =>
    rintro N ⟨E, ε, δ, h₀, hδ, hE, hzero, hε, hex₀, hex⟩
    let Rsub := LinearMap.range ε.hom
    let C := ModuleCat.of (p3_RSZAlg k Q)ᵐᵒᵖ (E 0 ⧸ Rsub)
    let p : E 0 ⟶ C := ModuleCat.ofHom Rsub.mkQ
    let ε' : C ⟶ E 1 := ModuleCat.ofHom (Submodule.liftQ Rsub (δ 0).hom (by
      rintro _ ⟨m, rfl⟩; exact congrArg (fun t => t.hom m) h₀))
    have hCd : HasInjectiveDimLE C d :=
      ⟨fun n => E (n + 1), ε', fun n => δ (n + 1),
       ModuleCat.hom_ext (LinearMap.ext fun q => by
         rcases Quotient.exists_rep q with ⟨y, rfl⟩
         exact congrArg (fun t => t.hom y) (hδ 0)),
       fun n => hδ (n + 1), fun n => hE (n + 1),
       fun n hn => hzero (n + 1) (Nat.succ_lt_succ hn),
       (ModuleCat.mono_iff_injective ε').mpr fun q₁ q₂ hq => sub_eq_zero.mp <| by
         rcases Submodule.Quotient.mk_surjective Rsub (q₁ - q₂) with ⟨y, hy⟩
         have h0 : (δ 0).hom y = 0 := by
           change ε'.hom (Submodule.Quotient.mk y) = 0; rw [hy, map_sub, hq, sub_self]
         rw [← hy, Submodule.Quotient.mk_eq_zero]
         exact (ShortComplex.moduleCat_exact_iff _).mp hex₀ y h0,
       (ShortComplex.moduleCat_exact_iff _).mpr fun y hy => by
         rcases (ShortComplex.moduleCat_exact_iff _).mp (hex 0) y hy with ⟨x, hx⟩
         exact ⟨Rsub.mkQ x, hx⟩,
       fun n => hex (n + 1)⟩
    have hp₀ : ε ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun m =>
      (Submodule.Quotient.mk_eq_zero Rsub).mpr ⟨m, rfl⟩)
    exact p3_rsz_id_one_inj hin (hE 0) (ih C hCd) ε p hp₀ hε
      ((ModuleCat.epi_iff_surjective p).mpr (Submodule.mkQ_surjective Rsub))
      ((ShortComplex.moduleCat_exact_iff _).mpr fun y hy =>
        (Submodule.Quotient.mk_eq_zero Rsub).mp hy)

end

section

open CategoryTheory CategoryTheory.Limits MulOpposite

private inductive p3_F2 : Type | o | i

private def p3_F2_equivBool : Bool ≃ p3_F2 where
  toFun b := if b then .i else .o
  invFun | .o => false | .i => true
  left_inv b := by cases b <;> rfl
  right_inv x := by cases x <;> rfl

private instance p3_F2_fintype : Fintype p3_F2 := Fintype.ofEquiv Bool p3_F2_equivBool

private def p3_F2_add : p3_F2 → p3_F2 → p3_F2
  | .o, x | x, .o => x | .i, .i => .o

private def p3_F2_mul : p3_F2 → p3_F2 → p3_F2
  | .i, .i => .i | _, _ => .o

private instance p3_F2_field : Field p3_F2 where
  zero := .o; one := .i; neg x := x; inv x := x
  add := p3_F2_add; mul := p3_F2_mul; sub := p3_F2_add
  nsmul := @nsmulRec p3_F2 ⟨.o⟩ ⟨p3_F2_add⟩
  zsmul := @zsmulRec p3_F2 ⟨.o⟩ ⟨p3_F2_add⟩ ⟨id⟩ (@nsmulRec p3_F2 ⟨.o⟩ ⟨p3_F2_add⟩)
  nnqsmul := _; qsmul := _
  sub_eq_add_neg _ _ := rfl; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc := by rintro (_ | _) (_ | _) (_ | _) <;> rfl
  zero_add := by rintro (_ | _) <;> rfl
  add_zero := by rintro (_ | _) <;> rfl
  add_comm := by rintro (_ | _) (_ | _) <;> rfl
  neg_add_cancel := by rintro (_ | _) <;> rfl
  mul_assoc := by rintro (_ | _) (_ | _) (_ | _) <;> rfl
  one_mul := by rintro (_ | _) <;> rfl
  mul_one := by rintro (_ | _) <;> rfl
  zero_mul := by rintro (_ | _) <;> rfl
  mul_zero := by rintro (_ | _) <;> rfl
  left_distrib := by rintro (_ | _) (_ | _) (_ | _) <;> rfl
  right_distrib := by rintro (_ | _) (_ | _) (_ | _) <;> rfl
  mul_comm := by rintro (_ | _) (_ | _) <;> rfl
  exists_pair_ne := ⟨.o, .i, fun h => p3_F2.noConfusion h⟩
  mul_inv_cancel := by rintro (_ | _) h; exacts [absurd rfl h, rfl]
  inv_zero := rfl; nnqsmul_def _ _ := rfl; qsmul_def _ _ := rfl

-- Connected 5-dim bound-quiver algebra A_1 = k Q_1 / J^2:
-- vertices {0, 1}, arrows 0 : 0 -> 0 (alpha), 1 : 1 -> 0 (beta), 2 : 1 -> 1 (gamma).
private abbrev p3_Q1 : p3_QData where
  V := Fin 2; E := Fin 3
  src | 0 => 0 | 1 => 1 | 2 => 1
  tgt | 0 => 0 | 1 => 0 | 2 => 1
  fV := inferInstance; dV := inferInstance; fE := inferInstance; dE := inferInstance

private abbrev p3_A1 : Type := p3_RSZAlg p3_F2 p3_Q1

private lemma p3_Q1_wconn : @IsWeaklyConnectedQuiver p3_Q1.V (p3_quiv p3_Q1) := by
  let _ : Quiver p3_Q1.V := p3_quiv p3_Q1
  refine ⟨⟨0⟩, fun u v => ?_⟩
  have h10 : Nonempty ((1 : p3_Q1.V) ⟶ (0 : p3_Q1.V)) := ⟨⟨(1 : Fin 3), rfl, rfl⟩⟩
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single (Or.inr h10)
  · exact .single (Or.inl h10)
  · exact .refl

-- Right A_1-module S_0 (dim 1, carrier p3_F2, e_0 acts as id, e_1 and all arrows as 0).
private instance p3_S0_mod : Module p3_A1ᵐᵒᵖ p3_F2 where
  smul r x := r.unop.fn (Sum.inl 0) * x
  one_smul x := one_mul x
  mul_smul r s x := by
    change (s.unop.fn (Sum.inl 0) * r.unop.fn (Sum.inl 0)) * x =
      r.unop.fn (Sum.inl 0) * (s.unop.fn (Sum.inl 0) * x)
    ring
  smul_zero _ := mul_zero _
  smul_add _ _ _ := mul_add _ _ _
  add_smul _ _ _ := add_mul _ _ _
  zero_smul _ := zero_mul _

private def p3_S0 : FDMod p3_F2 p3_A1 :=
  ⟨ModuleCat.of p3_A1ᵐᵒᵖ p3_F2, by
    let _ : Module p3_F2 (ModuleCat.of p3_A1ᵐᵒᵖ p3_F2) :=
      Module.compHom (ModuleCat.of p3_A1ᵐᵒᵖ p3_F2) (algebraMap p3_F2 p3_A1ᵐᵒᵖ)
    have : Finite (ModuleCat.of p3_A1ᵐᵒᵖ p3_F2) := by change Finite p3_F2; infer_instance
    exact Module.Finite.of_finite⟩

-- Right A_1-module P_0 = e_0 A_1 (dim 2, carrier Fin 2 -> p3_F2: (x_0 e_0 + x_1 alpha)).
private instance p3_P0_mod : Module p3_A1ᵐᵒᵖ (Fin 2 → p3_F2) where
  smul r x := ![r.unop.fn (Sum.inl 0) * x 0,
                r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0]
  one_smul x := funext fun i => by
    fin_cases i
    · exact one_mul (x 0)
    · exact (congrArg₂ (· + ·) (one_mul (x 1)) (zero_mul (x 0))).trans (add_zero _)
  mul_smul r s x := funext fun i => by
    fin_cases i
    · change (s.unop.fn (Sum.inl 0) * r.unop.fn (Sum.inl 0)) * x 0 =
        r.unop.fn (Sum.inl 0) * (s.unop.fn (Sum.inl 0) * x 0)
      ring
    · change (s.unop.fn (Sum.inl 0) * r.unop.fn (Sum.inl 0)) * x 1 +
          (s.unop.fn (Sum.inl 0) * r.unop.fn (Sum.inr 0) +
            s.unop.fn (Sum.inr 0) * r.unop.fn (Sum.inl 0)) * x 0 =
        r.unop.fn (Sum.inl 0) * (s.unop.fn (Sum.inl 0) * x 1 + s.unop.fn (Sum.inr 0) * x 0) +
          r.unop.fn (Sum.inr 0) * (s.unop.fn (Sum.inl 0) * x 0)
      ring
  smul_zero r := funext fun i => by
    fin_cases i
    · exact mul_zero _
    · change r.unop.fn (Sum.inl 0) * 0 + r.unop.fn (Sum.inr 0) * 0 = 0; ring
  smul_add r x y := funext fun i => by
    fin_cases i
    · exact mul_add _ (x 0) (y 0)
    · change r.unop.fn (Sum.inl 0) * (x 1 + y 1) + r.unop.fn (Sum.inr 0) * (x 0 + y 0) =
        (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) +
        (r.unop.fn (Sum.inl 0) * y 1 + r.unop.fn (Sum.inr 0) * y 0)
      ring
  add_smul r s x := funext fun i => by
    fin_cases i
    · exact add_mul (r.unop.fn (Sum.inl 0)) (s.unop.fn (Sum.inl 0)) (x 0)
    · change (r.unop.fn (Sum.inl 0) + s.unop.fn (Sum.inl 0)) * x 1 +
          (r.unop.fn (Sum.inr 0) + s.unop.fn (Sum.inr 0)) * x 0 =
        (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) +
        (s.unop.fn (Sum.inl 0) * x 1 + s.unop.fn (Sum.inr 0) * x 0)
      ring
  zero_smul x := funext fun i => by
    fin_cases i
    · exact zero_mul (x 0)
    · change (0 : p3_F2) * x 1 + 0 * x 0 = 0; ring

private def p3_P0 : FDMod p3_F2 p3_A1 :=
  ⟨ModuleCat.of p3_A1ᵐᵒᵖ (Fin 2 → p3_F2), by
    let _ : Module p3_F2 (ModuleCat.of p3_A1ᵐᵒᵖ (Fin 2 → p3_F2)) :=
      Module.compHom (ModuleCat.of p3_A1ᵐᵒᵖ (Fin 2 → p3_F2)) (algebraMap p3_F2 p3_A1ᵐᵒᵖ)
    have : Finite (ModuleCat.of p3_A1ᵐᵒᵖ (Fin 2 → p3_F2)) := by
      change Finite (Fin 2 → p3_F2); infer_instance
    exact Module.Finite.of_finite⟩

private lemma p3_P0_proj : Projective p3_P0.obj := by
  let iMap : p3_P0.obj ⟶ ModuleCat.of p3_A1ᵐᵒᵖ p3_A1 := ModuleCat.ofHom
    { toFun := fun x => x 0 • p3_e p3_F2 (Q := p3_Q1) 0 + x 1 • p3_arr p3_F2 (Q := p3_Q1) 0
      map_add' := fun x y => p3_RSZAlg_ext fun j => by
        change (x 0 + y 0) * _ + (x 1 + y 1) * _ = (x 0 * _ + x 1 * _) + (y 0 * _ + y 1 * _)
        ring
      map_smul' := fun r x => p3_RSZAlg_ext fun j => by
        rcases j with v | e
        · change (r.unop.fn (Sum.inl 0) * x 0) * (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl v) +
            (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) * 0 =
            (x 0 * (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl v) + x 1 * 0) * r.unop.fn (Sum.inl v)
          by_cases hv : v = 0
          · subst hv; have h1 : (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl 0) = 1 := by simp [p3_e]
            rw [h1]; ring
          · have h0 : (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl v) = 0 := by simp [p3_e, hv]
            rw [h0]; ring
        · change (r.unop.fn (Sum.inl 0) * x 0) * 0 +
            (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) *
              (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e) =
            (x 0 * (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl (p3_Q1.src e)) + x 1 * 0) *
              r.unop.fn (Sum.inr e) +
            (x 0 * 0 + x 1 * (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e)) *
              r.unop.fn (Sum.inl (p3_Q1.tgt e))
          by_cases he : e = 0
          · subst he
            have ha1 : (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr 0) = 1 := by simp [p3_arr]
            have he1 : (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl 0) = 1 := by simp [p3_e]
            change (r.unop.fn (Sum.inl 0) * x 0) * 0 +
                (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) *
                  (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr 0) =
                (x 0 * (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl 0) + x 1 * 0) *
                  r.unop.fn (Sum.inr 0) +
                (x 0 * 0 + x 1 * (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr 0)) *
                  r.unop.fn (Sum.inl 0)
            rw [ha1, he1]; ring
          · have ha0 : (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e) = 0 :=
              if_neg (fun h => he (Sum.inr.inj h))
            have hs1 : p3_Q1.src e = 1 := by fin_cases e; exacts [absurd rfl he, rfl, rfl]
            rw [ha0, hs1]
            have he0 : (p3_e p3_F2 (Q := p3_Q1) 0).fn (Sum.inl 1) = 0 := by
              change (if (Sum.inl (1 : Fin 2) : p3_Q1.V ⊕ p3_Q1.E) = Sum.inl 0
                then (1 : p3_F2) else 0) = 0
              exact if_neg (fun h => by have := congrArg Fin.val (Sum.inl.inj h); omega)
            rw [he0]; ring }
  let rMap : ModuleCat.of p3_A1ᵐᵒᵖ p3_A1 ⟶ p3_P0.obj := ModuleCat.ofHom
    { toFun := fun a => ![a.fn (Sum.inl 0), a.fn (Sum.inr 0)]
      map_add' := fun a b => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun r a => funext fun i => by
        fin_cases i
        · change a.fn (Sum.inl 0) * r.unop.fn (Sum.inl 0) =
            r.unop.fn (Sum.inl 0) * a.fn (Sum.inl 0)
          ring
        · change a.fn (Sum.inl 0) * r.unop.fn (Sum.inr 0) +
            a.fn (Sum.inr 0) * r.unop.fn (Sum.inl 0) =
            r.unop.fn (Sum.inl 0) * a.fn (Sum.inr 0) +
            r.unop.fn (Sum.inr 0) * a.fn (Sum.inl 0)
          ring }
  have hir : iMap ≫ rMap = 𝟙 p3_P0.obj := ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun i => by
      fin_cases i
      · change x 0 * 1 + x 1 * 0 = x 0; ring
      · change x 0 * 0 + x 1 * 1 = x 1; ring)
  have hfree : Projective (ModuleCat.of p3_A1ᵐᵒᵖ p3_A1) :=
    { factors := fun f g hg => by
        rcases (ModuleCat.epi_iff_surjective g).mp hg (f.hom 1) with ⟨q, hq⟩
        refine ⟨ModuleCat.ofHom
          { toFun := fun a => op a • q
            map_add' := fun a b => by change (op a + op b) • q = _; exact add_smul _ _ _
            map_smul' := fun r a => by
              change op (a * r.unop) • q = r • (op a • q)
              rw [op_mul, mul_smul, op_unop] },
          ModuleCat.hom_ext (LinearMap.ext fun a => by
            change g.hom (op a • q) = f.hom a
            rw [g.hom.map_smul, hq, ← f.hom.map_smul]
            exact congrArg f.hom (one_mul a))⟩ }
  exact @p3_projective_of_retract _ _ _ _ hfree iMap rMap hir

private lemma p3_indec_of_card_le {M : ModuleCat.{0} p3_A1ᵐᵒᵖ} [Finite M]
    (hcard : Nat.card M = 2 ∨ (Nat.card M = 4 ∧ ∀ f : M ⟶ M, f ≫ f = f → f = 0 ∨ f = 𝟙 M)) :
    IsIndecomposable M := by
  have hne : ¬ IsZero M := fun hz => by
    have : Subsingleton M := ⟨fun a b => by
      have := congrArg (fun g : M ⟶ M => g.hom a) (hz.eq_of_src (𝟙 M) 0)
      have hb := congrArg (fun g : M ⟶ M => g.hom b) (hz.eq_of_src (𝟙 M) 0)
      exact this.trans hb.symm⟩
    have : Nat.card M ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  refine ⟨hne, fun U V ⟨e⟩ => ?_⟩
  rcases hcard with h2 | ⟨_, hidem⟩
  · have hmul : Nat.card U * Nat.card V = 2 := by
      let bEquiv : (U ⊞ V : ModuleCat.{0} p3_A1ᵐᵒᵖ) ≃ (U × V) :=
        { toFun := fun z => ((biprod.fst : U ⊞ V ⟶ U).hom z, (biprod.snd : U ⊞ V ⟶ V).hom z)
          invFun := fun p => (biprod.inl : U ⟶ U ⊞ V).hom p.1 + (biprod.inr : V ⟶ U ⊞ V).hom p.2
          left_inv := fun z =>
            congrArg (fun g : U ⊞ V ⟶ U ⊞ V => g.hom z) (biprod.total (X := U) (Y := V))
          right_inv := fun ⟨u, v⟩ => Prod.ext
            (by
              have h1 := congrArg (fun g : U ⟶ U => g.hom u) (biprod.inl_fst (X := U) (Y := V))
              have h2 := congrArg (fun g : V ⟶ U => g.hom v) (biprod.inr_fst (X := U) (Y := V))
              simp only [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (add_zero u))
            (by
              have h1 := congrArg (fun g : U ⟶ V => g.hom u) (biprod.inl_snd (X := U) (Y := V))
              have h2 := congrArg (fun g : V ⟶ V => g.hom v) (biprod.inr_snd (X := U) (Y := V))
              simp only [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (zero_add v)) }
      rw [← Nat.card_prod, ← Nat.card_congr (e.toLinearEquiv.toEquiv.trans bEquiv), h2]
    by_contra hboth
    have hnot : ¬ IsZero U ∧ ¬ IsZero V := ⟨fun h => hboth (Or.inl h), fun h => hboth (Or.inr h)⟩
    have : Finite U := Nat.finite_of_card_ne_zero (fun h => by rw [h, zero_mul] at hmul; omega)
    have : Finite V := Nat.finite_of_card_ne_zero (fun h => by rw [h, mul_zero] at hmul; omega)
    have hU : 1 < Nat.card U := by
      by_contra h
      have hsub : Subsingleton U := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact hnot.1 (by rw [IsZero.iff_id_eq_zero]; ext x; exact hsub.elim x 0)
    have hV : 1 < Nat.card V := by
      by_contra h
      have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact hnot.2 (by rw [IsZero.iff_id_eq_zero]; ext x; exact hsub.elim x 0)
    have : 4 ≤ Nat.card U * Nat.card V := Nat.mul_le_mul hU hV
    omega
  · let p : M ⟶ M := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hp : p ≫ p = p := by simp [p]
    rcases hidem p hp with hp0 | hp1
    · left; rw [IsZero.iff_id_eq_zero]
      have : (biprod.inl : U ⟶ U ⊞ V) ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst = 0 := by simp [hp0]
      simpa [p] using this
    · right; rw [IsZero.iff_id_eq_zero]
      have : (biprod.inr : V ⟶ U ⊞ V) ≫ e.inv ≫ p ≫ e.hom ≫ biprod.snd = 0 := by simp [p]
      have h1 : (biprod.inr : V ⟶ U ⊞ V) ≫ e.inv ≫ 𝟙 M ≫ e.hom ≫ biprod.snd = 𝟙 V := by simp
      rw [hp1] at this; exact h1.symm.trans this

private lemma p3_S0_indec : IsIndecomposable p3_S0.obj := by
  have : Finite p3_S0.obj := by change Finite p3_F2; infer_instance
  refine p3_indec_of_card_le (Or.inl ?_)
  change Nat.card p3_F2 = 2
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr p3_F2_equivBool, Fintype.card_bool]

private lemma p3_P0_indec : IsIndecomposable p3_P0.obj := by
  have : Finite p3_P0.obj := by change Finite (Fin 2 → p3_F2); infer_instance
  refine p3_indec_of_card_le (Or.inr ⟨?_, fun f hf => ?_⟩)
  · change Nat.card (Fin 2 → p3_F2) = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ← Fintype.card_congr p3_F2_equivBool, Fintype.card_bool]
    rfl
  let c0 := f.hom ![.i, .o] 0
  let c1 := f.hom ![.i, .o] 1
  have hform : ∀ x : Fin 2 → p3_F2, f.hom x = ![c0 * x 0, c0 * x 1 + c1 * x 0] := fun x => by
    let r0 : p3_A1ᵐᵒᵖ := op (x 0 • p3_e p3_F2 (Q := p3_Q1) 0 + x 1 • p3_arr p3_F2 (Q := p3_Q1) 0)
    let e0 : p3_P0.obj := (![.i, .o] : Fin 2 → p3_F2)
    let x' : p3_P0.obj := x
    have hx : x' = r0 • e0 := funext fun i => by
      fin_cases i
      · change x 0 = (x 0 * 1 + x 1 * 0) * (1 : p3_F2); ring
      · change x 1 = (x 0 * 1 + x 1 * 0) * 0 + (x 0 * 0 + x 1 * 1) * (1 : p3_F2); ring
    have hm : f.hom x' = r0 • f.hom e0 := (congrArg f.hom hx).trans (f.hom.map_smul r0 e0)
    refine (show (f.hom x : Fin 2 → p3_F2) = (r0 • f.hom e0 : p3_P0.obj) from hm).trans ?_
    funext i; fin_cases i
    · change (x 0 * 1 + x 1 * 0) * c0 = c0 * x 0; ring
    · change (x 0 * 1 + x 1 * 0) * c1 + (x 0 * 0 + x 1 * 1) * c0 = c0 * x 1 + c1 * x 0; ring
  have hff1 : (f.hom (f.hom ![.i, .o]) : Fin 2 → p3_F2) 1 = (f.hom ![.i, .o] : Fin 2 → p3_F2) 1 :=
    congrFun (congrArg (fun g : p3_P0.obj ⟶ p3_P0.obj => g.hom ![.i, .o]) hf) 1
  rw [hform ![.i, .o], hform _] at hff1; dsimp at hff1
  cases hc0 : c0 <;> cases hc1 : c1
  · left; refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    change (f.hom x : Fin 2 → p3_F2) i = 0
    rw [hform x, hc0, hc1]; fin_cases i <;> rfl
  · rw [hc0, hc1] at hff1; cases hff1
  · right; refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    change (f.hom x : Fin 2 → p3_F2) i = (x : Fin 2 → p3_F2) i
    rw [hform x, hc0, hc1]; fin_cases i
    · exact one_mul _
    · change (1 : p3_F2) * (x : Fin 2 → p3_F2) 1 + 0 * (x : Fin 2 → p3_F2) 0 = _
      rw [one_mul, zero_mul, add_zero]; rfl
  · rw [hc0, hc1] at hff1; cases hff1

private lemma p3_S0_not_inj : ¬ Injective p3_S0.obj := fun hI => by
  rcases p3_inj_preimage_arrow hI (1 : Fin 3) (.i : p3_S0.obj) rfl
    (fun r hr => by change r.fn (Sum.inl 0) * 1 = 0; rw [hr 0, zero_mul]) with ⟨w, hw⟩
  change p3_F2_mul .o w = .i at hw
  cases hw

private lemma p3_P0_not_inj : ¬ Injective p3_P0.obj := fun hI => by
  rcases p3_inj_preimage_arrow hI (1 : Fin 3) (![.o, .i] : p3_P0.obj)
    (funext fun i => by fin_cases i <;> rfl)
    (fun r hr => funext fun i => by
      fin_cases i
      · change r.fn (Sum.inl 0) * 0 = 0; exact mul_zero _
      · change r.fn (Sum.inl 0) * 1 + r.fn (Sum.inr 0) * 0 = 0
        rw [hr 0, mul_zero, zero_mul, add_zero]) with ⟨w, hw⟩
  have h1 : (0 : p3_F2) * w 1 + 0 * w 0 = .i := congrFun hw 1
  rw [zero_mul, zero_mul, add_zero] at h1; cases h1

private def p3_iota : p3_S0 ⟶ p3_P0 := ObjectProperty.homMk <| ModuleCat.ofHom
  { toFun := fun c => ![.o, c]
    map_add' := fun a b => funext fun i => by fin_cases i <;> simp; rfl
    map_smul' := fun r c => funext fun i => by
      fin_cases i
      · change (0 : p3_F2) = r.unop.fn (Sum.inl 0) * 0; exact (mul_zero _).symm
      · change r.unop.fn (Sum.inl 0) * c = r.unop.fn (Sum.inl 0) * c + r.unop.fn (Sum.inr 0) * 0
        rw [mul_zero, add_zero] }

private def p3_pi : p3_P0 ⟶ p3_S0 := ObjectProperty.homMk <| ModuleCat.ofHom
  { toFun := fun x => x 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private lemma p3_cover : IsProjectiveCoverSeq p3_iota.hom p3_pi.hom := by
  have h0 : p3_iota.hom ≫ p3_pi.hom = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  refine ⟨p3_P0_proj, h0,
    { mono_f := (ModuleCat.mono_iff_injective _).mpr fun a b h => congrFun h 1
      epi_g := (ModuleCat.epi_iff_surjective _).mpr fun c => ⟨![c, .o], rfl⟩
      exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x (hx : x 0 = .o) =>
        ⟨x 1, funext fun i => by fin_cases i; exacts [hx.symm, rfl]⟩ },
    fun Q u hu => (ModuleCat.epi_iff_surjective _).mpr fun x => ?_⟩
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hu
  rcases hsurj .i with ⟨q, hq : (u.hom q) 0 = .i⟩
  let y : p3_P0.obj := u.hom q
  have hy0 : y 0 = .i := hq
  let a : p3_A1 := x 0 • p3_e p3_F2 (Q := p3_Q1) 0 +
    (x 1 - x 0 * y 1) • p3_arr p3_F2 (Q := p3_Q1) 0
  refine ⟨op a • q, ?_⟩
  rw [u.hom.map_smul]
  funext i; fin_cases i
  · change (x 0 * 1 + (x 1 - x 0 * y 1) * 0) * y 0 = x 0
    rw [hy0]
    change (x 0 * 1 + (x 1 - x 0 * y 1) * 0) * (1 : p3_F2) = x 0
    ring
  · change (x 0 * 1 + (x 1 - x 0 * y 1) * 0) * y 1 +
      (x 0 * 0 + (x 1 - x 0 * y 1) * 1) * y 0 = x 1
    rw [hy0]
    change (x 0 * 1 + (x 1 - x 0 * y 1) * 0) * y 1 +
      (x 0 * 0 + (x 1 - x 0 * y 1) * 1) * (1 : p3_F2) = x 1
    ring

private lemma p3_S0_not_proj : ¬ Projective p3_S0.obj := fun hP => by
  have := hP
  have : Epi p3_pi.hom := p3_cover.2.choose_spec.1.epi_g
  let s := Projective.factorThru (𝟙 p3_S0.obj) p3_pi.hom
  have hs : s ≫ p3_pi.hom = 𝟙 p3_S0.obj := Projective.factorThru_comp (𝟙 p3_S0.obj) p3_pi.hom
  have hepi : Epi s := p3_cover.2.choose_spec.2 p3_S0.obj s (by rw [hs]; infer_instance)
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  rcases hsurj ![.o, .o] with ⟨b, hb⟩
  rcases hsurj ![.o, .i] with ⟨c, hc⟩
  rcases hsurj ![.i, .o] with ⟨d, hd⟩
  cases b <;> cases c <;> cases d
  · cases congrFun (hb.symm.trans hc) 1
  · cases congrFun (hb.symm.trans hc) 1
  · cases congrFun (hb.symm.trans hd) 0
  · cases congrFun (hc.symm.trans hd) 0
  · cases congrFun (hc.symm.trans hd) 0
  · cases congrFun (hb.symm.trans hd) 0
  · cases congrFun (hb.symm.trans hc) 1
  · cases congrFun (hb.symm.trans hc) 1

private lemma p3_pi_factors_inj : FactorsThroughInjective p3_pi.hom := by
  let E : ModuleCat.{0} p3_A1ᵐᵒᵖ := ModuleCat.of p3_A1ᵐᵒᵖ (p3_DualRight p3_F2 p3_A1)
  have hE : Injective E := p3_dualRight_injective p3_F2 p3_A1
  -- Embed P_0 -> D(A_1) via e_0 |-> alpha^*, alpha |-> e_0^*, and retract D(A_1) -> S_0 via phi |-> phi(alpha).
  let f : p3_P0.obj ⟶ E := ModuleCat.ofHom
    { toFun := fun x => ⟨{
        toFun := fun a => a.fn (Sum.inr 0) * x 0 + a.fn (Sum.inl 0) * x 1
        map_add' := fun a b => by
          change (a.fn (Sum.inr 0) + b.fn (Sum.inr 0)) * x 0 +
            (a.fn (Sum.inl 0) + b.fn (Sum.inl 0)) * x 1 =
            (a.fn (Sum.inr 0) * x 0 + a.fn (Sum.inl 0) * x 1) +
            (b.fn (Sum.inr 0) * x 0 + b.fn (Sum.inl 0) * x 1)
          ring
        map_smul' := fun c a => by
          change (c * a.fn (Sum.inr 0)) * x 0 + (c * a.fn (Sum.inl 0)) * x 1 =
            c * (a.fn (Sum.inr 0) * x 0 + a.fn (Sum.inl 0) * x 1)
          ring }⟩
      map_add' := fun x y => by
        refine congrArg p3_DualRight.mk (LinearMap.ext fun a => ?_)
        change a.fn (Sum.inr 0) * (x 0 + y 0) + a.fn (Sum.inl 0) * (x 1 + y 1) =
          (a.fn (Sum.inr 0) * x 0 + a.fn (Sum.inl 0) * x 1) +
          (a.fn (Sum.inr 0) * y 0 + a.fn (Sum.inl 0) * y 1)
        ring
      map_smul' := fun r x => by
        refine congrArg p3_DualRight.mk (LinearMap.ext fun a => ?_)
        change a.fn (Sum.inr 0) * (r.unop.fn (Sum.inl 0) * x 0) +
          a.fn (Sum.inl 0) * (r.unop.fn (Sum.inl 0) * x 1 + r.unop.fn (Sum.inr 0) * x 0) =
          (r.unop.fn (Sum.inl 0) * a.fn (Sum.inr 0) +
            r.unop.fn (Sum.inr 0) * a.fn (Sum.inl 0)) * x 0 +
          (r.unop.fn (Sum.inl 0) * a.fn (Sum.inl 0)) * x 1
        ring }
  let g : E ⟶ p3_S0.obj := ModuleCat.ofHom
    { toFun := fun φ => φ.val (p3_arr p3_F2 (Q := p3_Q1) 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun r φ => by
        change φ.val (r.unop * p3_arr p3_F2 (Q := p3_Q1) 0) =
          r.unop.fn (Sum.inl 0) * φ.val (p3_arr p3_F2 (Q := p3_Q1) 0)
        have hmul : r.unop * p3_arr p3_F2 (Q := p3_Q1) 0 =
            r.unop.fn (Sum.inl 0) • p3_arr p3_F2 (Q := p3_Q1) 0 := by
          apply p3_RSZAlg_ext
          rintro (v | e)
          · fin_cases v <;> exact (mul_zero _).trans (mul_zero _).symm
          · change r.unop.fn (Sum.inl (p3_Q1.src e)) *
                (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e) +
              r.unop.fn (Sum.inr e) * (0 : p3_F2) =
              r.unop.fn (Sum.inl 0) * (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e)
            rw [mul_zero, add_zero]
            by_cases he : e = 0
            · subst he; rfl
            · have h0 : (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr e) = 0 :=
                if_neg (fun h => he (Sum.inr.inj h))
              rw [h0, mul_zero, mul_zero]
        rw [hmul, φ.val.map_smul]; rfl }
  refine ⟨E, hE, f, g, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inr 0) * x 0 +
    (p3_arr p3_F2 (Q := p3_Q1) 0).fn (Sum.inl 0) * x 1 = x 0
  simp [p3_arr]

private lemma p3_summand_not_inj {S Y : ModuleCat.{0} p3_A1ᵐᵒᵖ}
    (hS : IsIndecomposable S) (hY : IsIndecomposable Y) (hYi : ¬ Injective Y)
    (hd : IsDirectSummand S Y) : ¬ Injective S := by
  rcases hd with ⟨i, r, hir⟩
  let e : Y ≅ S ⊞ Limits.kernel r :=
    { hom := biprod.lift r (Limits.kernel.lift r (𝟙 Y - r ≫ i) (by simp [hir]))
      inv := biprod.desc i (Limits.kernel.ι r)
      hom_inv_id := by simp
      inv_hom_id := by
        apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext
        · simp [hir]
        · rw [← cancel_mono (Limits.kernel.ι r)]
          simp [Preadditive.comp_sub, reassoc_of% hir]
        · simp
        · rw [← cancel_mono (Limits.kernel.ι r)]
          simp [Preadditive.comp_sub, Limits.kernel.condition_assoc] }
  rcases hY.2 S (Limits.kernel r) ⟨e⟩ with hS0 | hK0
  · exact absurd hS0 hS.1
  · intro hSi
    have hri : r ≫ i = 𝟙 Y := by
      have hk : Limits.kernel.ι r = 0 := hK0.eq_of_src _ _
      have := e.hom_inv_id; simp [e, hk] at this; exact this
    exact hYi (@p3_injective_of_retract _ _ _ _ hSi r i hri)

theorem mathoverflow_335119_disproof :
    ¬ (∀ (k V A : Type) [Field k] [Fintype V] [Quiver.{1} V] [∀ u v : V, Fintype (u ⟶ v)]
        [Ring A] [Algebra k A],
        IsWeaklyConnectedQuiver V →
        IsAdmissibleQuiverAlgebra k V A →
        ∀ (X P K : FDMod k A) (ι : K ⟶ P) (π : P ⟶ X),
          IsIndecomposable X.obj →
          ¬ Projective X.obj →
          IsProjectiveCoverSeq ι.hom π.hom →
          ¬ Injective P.obj →
          (∀ S : ModuleCat.{0} Aᵐᵒᵖ, IsIndecomposable S →
            (IsDirectSummand S X.obj ∨ IsDirectSummand S P.obj ∨ IsDirectSummand S K.obj) →
            ¬ ∃ d : ℕ, HasInjectiveDimLE S d) →
          ∀ F : StableCoherentFunctor k A,
            IsStableHomFunctor X F →
            ¬ ∃ d : ℕ, HasStableFunctorInjDimLE F d) := by
  intro H
  have hinf : ∀ M : ModuleCat.{0} p3_A1ᵐᵒᵖ, ¬ Injective M → ¬ ∃ n : ℕ, HasInjectiveDimLE M n :=
    p3_rsz_inf_injDim (fun v => by fin_cases v; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])
  rcases ((stableCoherentFunctor_abelian_structure p3_F2 p3_A1).2.1 p3_S0).1 with ⟨F, hF⟩
  rcases (auslanderReiten_injective_coresolution p3_F2 p3_A1 p3_S0).2
    p3_S0 p3_P0 p3_iota p3_pi F p3_cover hF with ⟨⟨Z, d, horb⟩, hARgen⟩
  rcases hARgen Z d horb with ⟨I, ε, δ, h₀, hδ, hIinj, hIext, hImap, hε, hex₀, hex⟩
  -- Extract d 1 = e1.hom >> pi >> e2.inv, which factors through injective since pi does.
  have hd1fac : FactorsThroughInjective (d 1).hom := by
    rcases horb with ⟨_, _, _, _, e₁, e₂, _, _, _, _, hd1, _, _, _⟩
    rcases p3_pi_factors_inj with ⟨E, hE, a, b, hab⟩
    refine ⟨E, hE, e₁.hom.hom ≫ a, b ≫ e₂.inv.hom, ?_⟩
    have hd1' : (d 1).hom = e₁.hom.hom ≫ p3_pi.hom ≫ e₂.inv.hom := by
      have := congrArg (fun f : Z 1 ⟶ p3_S0 => f.hom) hd1
      simpa using congrArg (· ≫ e₂.inv.hom) this
    rw [hd1', ← hab]; simp [Category.assoc]
  have hδ1 : δ 1 = 0 :=
    (((ext1Functor_injective_equivalence p3_F2 p3_A1).2.1 (hIext 1) (hIext 2)).2.2
      (d 1) (δ 1) (hImap 1)).1.mpr hd1fac
  -- Truncate 0 -> F -> I 0 -> I 1 -> 0 to witness HasStableFunctorInjDimLE F 1.
  rcases (stableCoherentFunctor_abelian_structure p3_F2 p3_A1).1 with ⟨instAb, _⟩
  have hzeroObj : Limits.HasZeroObject (StableCoherentFunctor p3_F2 p3_A1) :=
    @Abelian.hasZeroObject _ _ instAb
  rcases hzeroObj.zero with ⟨Zf, hinit, hterm⟩
  have hZf0 : IsZero Zf := ⟨hinit, hterm⟩
  have hZfinj : Injective Zf := { factors := fun g _ _ => ⟨0, by simp [hZf0.eq_of_tgt g 0]⟩ }
  let Eseq : ℕ → StableCoherentFunctor p3_F2 p3_A1
    | 0 => I 0 | 1 => I 1 | _ + 2 => Zf
  let δseq : ∀ n : ℕ, Eseq n ⟶ Eseq (n + 1)
    | 0 => δ 0 | 1 => 0 | _ + 2 => 0
  have hZfObj : IsZero Zf.obj :=
    ⟨fun Y => ⟨⟨⟨0⟩, fun f => by
      ext M x
      have hz : IsZero (Zf.obj.obj M) := by
        rw [IsZero.iff_id_eq_zero]
        exact congrArg (fun t : Zf ⟶ Zf => t.hom.app M) (hZf0.eq_of_src (𝟙 Zf) 0)
      have := congrArg (fun g => g.hom x) (hz.eq_of_src (𝟙 _) 0)
      rw [show x = 0 from this, map_zero]; rfl⟩⟩,
     fun Y => ⟨⟨⟨0⟩, fun f => by
      ext M x
      have hz : IsZero (Zf.obj.obj M) := by
        rw [IsZero.iff_id_eq_zero]
        exact congrArg (fun t : Zf ⟶ Zf => t.hom.app M) (hZf0.eq_of_src (𝟙 Zf) 0)
      exact congrArg (fun g => g.hom (f.app M x)) (hz.eq_of_src (𝟙 _) 0)⟩⟩⟩
  have hF1 : HasStableFunctorInjDimLE F 1 := by
    refine ⟨Eseq, ε, δseq, h₀, fun n => by rcases n with _ | _ | n <;> exact comp_zero,
      fun n => by rcases n with _ | _ | n; exacts [hIinj 0, hIinj 1, hZfinj],
      fun n hn => by rcases n with _ | _ | n; exacts [by omega, by omega, hZf0],
      hε, hex₀, fun n => ?_⟩
    rcases n with _ | _ | n
    · have h1 : (δ 1).hom = 0 := by rw [hδ1]; rfl
      have hepi : Epi (δ 0).hom := (hex 0).epi_f h1
      exact ShortComplex.exact_of_g_is_cokernel _
        (Limits.CokernelCofork.IsColimit.ofπ _ _ (fun _ _ => 0)
          (fun g' eq' => by
            have := hepi
            rw [← cancel_epi (δ 0).hom, comp_zero, comp_zero]
            exact eq'.symm)
          (fun _ _ _ _ => hZfObj.eq_of_src _ _))
    · exact ShortComplex.exact_of_isZero_X₂ _ hZfObj
    · exact ShortComplex.exact_of_isZero_X₂ _ hZfObj
  refine @H p3_F2 p3_Q1.V p3_A1 _ inferInstance (p3_quiv p3_Q1) (p3_fArr p3_Q1) inferInstance
    inferInstance p3_Q1_wconn (p3_rsz_admissible p3_F2 p3_Q1) p3_S0 p3_P0 p3_S0 p3_iota p3_pi
    p3_S0_indec p3_S0_not_proj p3_cover p3_P0_not_inj (fun S hS hsum => hinf S ?_) F hF ⟨1, hF1⟩
  rcases hsum with h1 | h2 | h3
  · exact p3_summand_not_inj hS p3_S0_indec p3_S0_not_inj h1
  · exact p3_summand_not_inj hS p3_P0_indec p3_P0_not_inj h2
  · exact p3_summand_not_inj hS p3_S0_indec p3_S0_not_inj h3

end

end Mathoverflow335119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335119.main) :=
  Mathoverflow335119.mathoverflow_335119_disproof
