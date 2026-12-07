import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.RingTheory.Finiteness.Basic

open CategoryTheory

namespace OMA.S_mo_335119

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

/-- An object `S` is a direct summand of `Y` if there is a split monomorphism `S -> Y`. -/
def IsDirectSummand {C : Type*} [Category C] (S Y : C) : Prop :=
  ∃ (i : S ⟶ Y) (r : Y ⟶ S), i ≫ r = 𝟙 S

/-- An object `X` is indecomposable if it is nonzero and admits no decomposition as a binary
biproduct of two nonzero objects. -/
def IsIndecomposable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [Limits.HasBinaryBiproducts C] (X : C) : Prop :=
  ¬ Limits.IsZero X ∧
    ∀ U V : C, Nonempty (X ≅ U ⊞ V) → Limits.IsZero U ∨ Limits.IsZero V

/-- A pair of morphisms `iota : K -> P` and `pi : P -> X` of right `A`-modules forms a projective
cover short exact sequence `0 -> Omega^1(X) -> P -> X -> 0` if `P` is projective, `0 -> K -> P -> X
-> 0` is short exact, and `pi` is right minimal in the superfluous-kernel sense that any morphism
`u : Q -> P` with `u >> pi` epimorphic is itself epimorphic. -/
def IsProjectiveCoverSeq {A : Type} [Ring A] {K P X : ModuleCat.{0} Aᵐᵒᵖ}
    (ι : K ⟶ P) (π : P ⟶ X) : Prop :=
  Projective P ∧
    ∃ h : ι ≫ π = 0, (ShortComplex.mk ι π h).ShortExact ∧
      ∀ (Q : ModuleCat.{0} Aᵐᵒᵖ) (u : Q ⟶ P), Epi (u ≫ π) → Epi u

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

/-- Let `A` be a finite-dimensional connected bound-quiver algebra over a field `k`, and let `X` be
an indecomposable non-projective finite-dimensional right `A`-module of codominant dimension zero
with projective cover short exact sequence `0 -> Omega^1(X) -> P -> X -> 0`. If every
indecomposable direct summand of `X`, `P`, and `Omega^1(X)` has infinite injective dimension over
`A`, must the projectively stable Hom-functor `uHom_A(-, X)` also have infinite injective dimension
in `T(A)`? -/
theorem main :
    ∀ (k V A : Type) [Field k] [Fintype V] [Quiver.{1} V] [∀ u v : V, Fintype (u ⟶ v)]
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
          ¬ ∃ d : ℕ, HasStableFunctorInjDimLE F d := by
  sorry

end OMA.S_mo_335119
