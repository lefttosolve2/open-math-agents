import Mathlib.Algebra.DirectSum.Internal
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# MathOverflow 247953: Simplicial mapping spaces of CDGAs and acyclic tensor extensions

Reference: https://mathoverflow.net/questions/247953
Asked by David Carchedi, August 19, 2016.

Let `k` be a field of characteristic zero and `CDGA` the category of (cohomologically `ℤ`-graded,
unital, associative) graded-commutative differential graded `k`-algebras. Letting `Ω(Δ^n)` denote
the CDGA of polynomial differential forms on the algebraic `n`-simplex, `CDGA` carries a simplicial
enrichment with `n`-simplices `Map_n(A, B) = Hom_CDGA(A, B ⊗_k Ω(Δ^n))`. Every projective trivial
cofibration `A → C` induces a trivial Kan fibration `Map(C, B) → Map(A, B)` for every CDGA `B`.

The question asks whether `Map(C, B) → Map(A, B)` is still a trivial Kan fibration for every CDGA
map `f : A → C` (a weak equivalence / quasi-isomorphism) whose underlying map of graded `k`-algebras
has the form `A → A ⊗_k K` for an acyclic (not necessarily free) CDGA `K`.
-/

namespace OMA.S_mo_247953

open scoped BigOperators
open CategoryTheory Opposite

/-- A unital, associative, `ℤ`-graded graded-commutative algebra over a field `k` (following the
Koszul sign rule `a * b = (-1)^(|a| * |b|) b * a` on homogeneous elements). -/
structure GradedAlg (k : Type) [Field k] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  sub : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal sub
  one_mem : (1 : carrier) ∈ sub 0
  mul_mem : ∀ ⦃i j : ℤ⦄ ⦃a b : carrier⦄, a ∈ sub i → b ∈ sub j → a * b ∈ sub (i + j)
  graded_comm : ∀ ⦃i j : ℤ⦄ ⦃a b : carrier⦄,
    a ∈ sub i → b ∈ sub j → a * b = ((-1 : k) ^ (i.natAbs * j.natAbs)) • (b * a)

instance {k : Type} [Field k] (A : GradedAlg k) : Ring A.carrier := A.ring

instance {k : Type} [Field k] (A : GradedAlg k) : Algebra k A.carrier := A.algebra

/-- A morphism of `ℤ`-graded `k`-algebras (degree-preserving unital `k`-algebra homomorphism). -/
structure GradedAlgHom {k : Type} [Field k] (A B : GradedAlg k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_mem : ∀ ⦃i : ℤ⦄ ⦃a : A.carrier⦄, a ∈ A.sub i → toAlgHom a ∈ B.sub i

/-- Sequential composition of morphisms of `ℤ`-graded `k`-algebras. -/
def GradedAlgHom.comp {k : Type} [Field k] {A B C : GradedAlg k}
    (g : GradedAlgHom B C) (f : GradedAlgHom A B) : GradedAlgHom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_mem _ _ ha := g.map_mem (f.map_mem ha)

/-- Universal property characterizing the graded tensor product `T ≅ A ⊗_k B` of graded-commutative
`k`-algebras (with Koszul multiplication), equivalently the coproduct in `GradedAlg k`. -/
def IsGradedAlgCoproduct {k : Type} [Field k] (A B T : GradedAlg k)
    (inl : GradedAlgHom A T) (inr : GradedAlgHom B T) : Prop :=
  ∀ (R : GradedAlg k) (f : GradedAlgHom A R) (g : GradedAlgHom B R),
    ∃! h : GradedAlgHom T R, h.comp inl = f ∧ h.comp inr = g

/-- A cohomologically `ℤ`-graded commutative differential graded algebra (CDGA) over `k`, equipped
with a degree-`+1` graded `k`-derivation `d` satisfying `d ∘ d = 0`. -/
structure CDGA (k : Type) [Field k] extends GradedAlg k where
  d : carrier →ₗ[k] carrier
  d_mem : ∀ ⦃i : ℤ⦄ ⦃a : carrier⦄, a ∈ sub i → d a ∈ sub (i + 1)
  d_sq : ∀ a : carrier, d (d a) = 0
  leibniz : ∀ ⦃i : ℤ⦄ ⦃a : carrier⦄ (b : carrier),
    a ∈ sub i → d (a * b) = d a * b + ((-1 : k) ^ i.natAbs) • (a * d b)

/-- A morphism of CDGAs over `k`: a degree-preserving `k`-algebra homomorphism commuting with the
differentials. -/
structure CDGAHom {k : Type} [Field k] (A B : CDGA k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_mem : ∀ ⦃i : ℤ⦄ ⦃a : A.carrier⦄, a ∈ A.sub i → toAlgHom a ∈ B.sub i
  map_d : ∀ a : A.carrier, toAlgHom (A.d a) = B.d (toAlgHom a)

/-- The underlying morphism of graded `k`-algebras of a CDGA morphism. -/
def CDGAHom.toGradedAlgHom {k : Type} [Field k] {A B : CDGA k} (f : CDGAHom A B) :
    GradedAlgHom A.toGradedAlg B.toGradedAlg where
  toAlgHom := f.toAlgHom
  map_mem := f.map_mem

/-- Identity morphism of a CDGA. -/
def CDGAHom.id {k : Type} [Field k] (A : CDGA k) : CDGAHom A A where
  toAlgHom := AlgHom.id k A.carrier
  map_mem _ _ ha := ha
  map_d _ := rfl

/-- Composition of CDGA morphisms. -/
def CDGAHom.comp {k : Type} [Field k] {A B C : CDGA k}
    (g : CDGAHom B C) (f : CDGAHom A B) : CDGAHom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_mem _ _ ha := g.map_mem (f.map_mem ha)
  map_d a := (congrArg g.toAlgHom (f.map_d a)).trans (g.map_d (f.toAlgHom a))

/-- A CDGA morphism `f : A → B` is a quasi-isomorphism if it induces a bijection on cohomology
`H^m(A) → H^m(B)` in every degree `m ∈ ℤ`. -/
def IsQuasiIso {k : Type} [Field k] {A B : CDGA k} (f : CDGAHom A B) : Prop :=
  (∀ (m : ℤ) (b : B.carrier), b ∈ B.sub m → B.d b = 0 →
    ∃ a ∈ A.sub m, A.d a = 0 ∧ ∃ c ∈ B.sub (m - 1), f.toAlgHom a - b = B.d c) ∧
  (∀ (m : ℤ) (a : A.carrier), a ∈ A.sub m → A.d a = 0 →
    (∃ c ∈ B.sub (m - 1), f.toAlgHom a = B.d c) → ∃ a' ∈ A.sub (m - 1), a = A.d a')

/-- A unital CDGA `K` over `k` is acyclic if its unit map `k → K` is a quasi-isomorphism (so
`H^0(K) ≅ k` via the unit and `H^m(K) = 0` for all `m ≠ 0`). -/
def IsAcyclic {k : Type} [Field k] (K : CDGA k) : Prop :=
  (∀ x ∈ K.sub 0, K.d x = 0 →
    ∃ (c : k) (y : K.carrier), y ∈ K.sub (-1) ∧ x - algebraMap k K.carrier c = K.d y) ∧
  (∀ c : k, (∃ y ∈ K.sub (-1), algebraMap k K.carrier c = K.d y) → c = 0) ∧
  (∀ m : ℤ, m ≠ 0 → ∀ x ∈ K.sub m, K.d x = 0 → ∃ y ∈ K.sub (m - 1), x = K.d y)

/-- A CDGA morphism `f : A → C` has underlying graded-algebra map of the form `A → A ⊗_k K` if
there is a graded-algebra morphism `g : K → C` exhibiting `C` as `A ⊗_k K` with left inclusion
`f`. -/
def IsGradedTensorExtension {k : Type} [Field k] {A C : CDGA k}
    (f : CDGAHom A C) (K : CDGA k) : Prop :=
  ∃ g : GradedAlgHom K.toGradedAlg C.toGradedAlg,
    IsGradedAlgCoproduct A.toGradedAlg K.toGradedAlg C.toGradedAlg f.toGradedAlgHom g

/-- Universal property of the CDGA tensor product `T ≅ A ⊗_k B` (with Koszul multiplication and
Leibniz differential), equivalently the coproduct in `CDGA k`. -/
def IsCDGACoproduct {k : Type} [Field k] (A B T : CDGA k)
    (inl : CDGAHom A T) (inr : CDGAHom B T) : Prop :=
  ∀ (R : CDGA k) (f : CDGAHom A R) (g : CDGAHom B R),
    ∃! h : CDGAHom T R, h.comp inl = f ∧ h.comp inr = g

/-- Universal characterization of the CDGA `Ω(Δ^n) = k[t_0, ..., t_n, dt_0, ..., dt_n] /
(∑ t_i - 1, ∑ dt_i)` of algebraic differential forms on the `n`-simplex, as the free CDGA over `k`
generated by degree-`0` coordinates `t_0, ..., t_n` satisfying `∑ t_i = 1`. -/
def IsSimplexForms {k : Type} [Field k] {n : ℕ} (Ω : CDGA k) (t : Fin (n + 1) → Ω.carrier) :
    Prop :=
  (∀ i : Fin (n + 1), t i ∈ Ω.sub 0) ∧
  (∑ i : Fin (n + 1), t i = 1) ∧
  ∀ (R : CDGA k) (r : Fin (n + 1) → R.carrier),
    (∀ i : Fin (n + 1), r i ∈ R.sub 0) → ∑ i : Fin (n + 1), r i = 1 →
    ∃! φ : CDGAHom Ω R, ∀ i : Fin (n + 1), φ.toAlgHom (t i) = r i

/-- The simplicial CDGA `Ω(Δ^•)` of algebraic differential forms on the standard simplices over `k`,
with pullback along `θ : [m] → [n]` sending `t_j` to `∑_{θ(i) = j} t_i`. -/
structure SimplicialDeRham (k : Type) [Field k] where
  obj : SimplexCategory → CDGA k
  coord : ∀ Δ : SimplexCategory, Fin (Δ.len + 1) → (obj Δ).carrier
  isForms : ∀ Δ : SimplexCategory, IsSimplexForms (obj Δ) (coord Δ)
  pullback : ∀ ⦃Δ₁ Δ₂ : SimplexCategory⦄, (Δ₁ ⟶ Δ₂) → CDGAHom (obj Δ₂) (obj Δ₁)
  pullback_coord : ∀ ⦃Δ₁ Δ₂ : SimplexCategory⦄ (θ : Δ₁ ⟶ Δ₂) (j : Fin (Δ₂.len + 1)),
    (pullback θ).toAlgHom (coord Δ₂ j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Δ₁.len + 1) => θ.toOrderHom i = j), coord Δ₁ i

/-- Simplicial CDGA structure `Δ ↦ B ⊗_k Ω(Δ)` exhibiting the functorial tensor product of a CDGA
`B` with `Ω(Δ^•)`. -/
structure TensorWithForms {k : Type} [Field k] (Ω : SimplicialDeRham k) (B : CDGA k) where
  obj : SimplexCategory → CDGA k
  inl : ∀ Δ : SimplexCategory, CDGAHom B (obj Δ)
  inr : ∀ Δ : SimplexCategory, CDGAHom (Ω.obj Δ) (obj Δ)
  isTensor : ∀ Δ : SimplexCategory, IsCDGACoproduct B (Ω.obj Δ) (obj Δ) (inl Δ) (inr Δ)
  map : ∀ ⦃Δ₁ Δ₂ : SimplexCategory⦄, (Δ₁ ⟶ Δ₂) → CDGAHom (obj Δ₂) (obj Δ₁)
  map_inl : ∀ ⦃Δ₁ Δ₂ : SimplexCategory⦄ (θ : Δ₁ ⟶ Δ₂), (map θ).comp (inl Δ₂) = inl Δ₁
  map_inr : ∀ ⦃Δ₁ Δ₂ : SimplexCategory⦄ (θ : Δ₁ ⟶ Δ₂),
    (map θ).comp (inr Δ₂) = (inr Δ₁).comp (Ω.pullback θ)
  map_id : ∀ Δ : SimplexCategory, map (𝟙 Δ) = CDGAHom.id (obj Δ)
  map_comp : ∀ ⦃Δ₁ Δ₂ Δ₃ : SimplexCategory⦄ (θ₁ : Δ₁ ⟶ Δ₂) (θ₂ : Δ₂ ⟶ Δ₃),
    map (θ₁ ≫ θ₂) = (map θ₁).comp (map θ₂)

/-- The simplicial mapping space `Map(A, B)` with `Map_n(A, B) = Hom_CDGA(A, B ⊗_k Ω(Δ^n))`. -/
def mappingSSet {k : Type} [Field k] {Ω : SimplicialDeRham k} {B : CDGA k}
    (T : TensorWithForms Ω B) (A : CDGA k) : SSet.{0} where
  obj Δ := CDGAHom A (T.obj Δ.unop)
  map θ := TypeCat.ofHom fun g => (T.map θ.unop).comp g
  map_id Δ := congrArg TypeCat.ofHom (funext fun g =>
    congrArg (fun h => h.comp g) (T.map_id Δ.unop))
  map_comp θ₁ θ₂ := congrArg TypeCat.ofHom (funext fun g =>
    congrArg (fun h => h.comp g) (T.map_comp θ₂.unop θ₁.unop))

/-- The simplicial map `Map(C, B) → Map(A, B)` induced by precomposition with a CDGA morphism
`f : A → C`. -/
def precompMappingSSet {k : Type} [Field k] {Ω : SimplicialDeRham k} {B : CDGA k}
    (T : TensorWithForms Ω B) {A C : CDGA k} (f : CDGAHom A C) :
    mappingSSet T C ⟶ mappingSSet T A where
  app _ := TypeCat.ofHom fun g => g.comp f
  naturality _ _ _ := rfl

/-- A morphism of simplicial sets is a trivial Kan fibration if it has the right lifting property
with respect to every boundary inclusion `∂Δ^n ↪ Δ^n` (`n ≥ 0`). -/
def IsTrivialKanFibration {X Y : SSet.{0}} (p : X ⟶ Y) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{0} n).ι p

/-- Does every quasi-isomorphism `f : A → C` of CDGAs over a field `k` of characteristic zero whose
underlying graded-algebra map has the form `A → A ⊗_k K` with `K` acyclic induce a trivial Kan
fibration `Map(C, B) → Map(A, B)` for every CDGA `B`? -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (Ω : SimplicialDeRham k)
      (A C K B : CDGA k) (f : CDGAHom A C) (T : TensorWithForms Ω B),
      IsAcyclic K →
      IsQuasiIso f →
      IsGradedTensorExtension f K →
      IsTrivialKanFibration (precompMappingSSet T f) := by
  sorry

end OMA.S_mo_247953
