import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace OMA.S_mo_440009

/-- A generalized Cartan matrix `A` (Kac, Section 1.1): diagonal entries equal `2`,
off-diagonal entries are non-positive, and `A i j = 0` if and only if `A j i = 0`. -/
def IsGeneralizedCartanMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, A i i = 2) ∧
  (∀ i j : Fin n, i ≠ j → A i j ≤ 0) ∧
  (∀ i j : Fin n, A i j = 0 ↔ A j i = 0)

/-- Indecomposability of an `n x n` integer matrix `A`: `n > 0` and no proper nonempty subset of
indices is disconnected from its complement. -/
def IsIndecomposableMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0

/-- An affine generalized Cartan matrix (Kac, Theorem 4.3 (Aff)): an indecomposable generalized
Cartan matrix of corank `1` admitting a strictly positive integer vector in its kernel. -/
def IsAffineGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsGeneralizedCartanMatrix A ∧
  IsIndecomposableMatrix A ∧
  (A.map (Int.cast : ℤ → ℂ)).rank + 1 = n ∧
  ∃ u : Fin n → ℕ, (∀ i : Fin n, 0 < u i) ∧ A.mulVec (fun i => (u i : ℤ)) = 0

/-- A complex Kac-Moody Lie algebra `g = g(A)` associated with an `n x n` generalized Cartan
matrix `A` (Kac, Sections 1.1--1.3, Theorem 1.2): an abelian Cartan subalgebra of dimension
`2 * n - rank(A)` with linearly independent simple roots and simple coroots satisfying
`<simpleCoroot i, simpleRoot j> = A i j`, together with Chevalley generators `e i, f i`
satisfying the Kac-Moody and Serre relations, generating `g`, and such that every ideal of `g`
intersecting `cartan` trivially is zero. -/
structure KacMoodyRealization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (g : Type)
    [LieRing g] [LieAlgebra ℂ g] where
  cartan : LieSubalgebra ℂ g
  cartan_abelian : ∀ x ∈ cartan, ∀ y ∈ cartan, ⁅x, y⁆ = 0
  cartan_finite : Module.Finite ℂ cartan
  cartan_finrank : Module.finrank ℂ cartan + (A.map (Int.cast : ℤ → ℂ)).rank = 2 * n
  simpleRoot : Fin n → Module.Dual ℂ cartan
  simpleCoroot : Fin n → cartan
  simpleRoot_linearIndependent : LinearIndependent ℂ simpleRoot
  simpleCoroot_linearIndependent : LinearIndependent ℂ simpleCoroot
  pairing : ∀ i j : Fin n, simpleRoot j (simpleCoroot i) = (A i j : ℂ)
  e : Fin n → g
  f : Fin n → g
  bracket_h_e : ∀ (h : cartan) (i : Fin n), ⁅(h : g), e i⁆ = simpleRoot i h • e i
  bracket_h_f : ∀ (h : cartan) (i : Fin n), ⁅(h : g), f i⁆ = (-simpleRoot i h) • f i
  bracket_e_f : ∀ i j : Fin n, ⁅e i, f j⁆ = if i = j then (simpleCoroot i : g) else 0
  serre_e : ∀ i j : Fin n, i ≠ j →
    ((LieAlgebra.ad ℂ g (e i)) ^ (1 - A i j).toNat) (e j) = 0
  serre_f : ∀ i j : Fin n, i ≠ j →
    ((LieAlgebra.ad ℂ g (f i)) ^ (1 - A i j).toNat) (f j) = 0
  generates :
    LieSubalgebra.lieSpan ℂ g ((cartan : Set g) ∪ Set.range e ∪ Set.range f) = ⊤
  radical_trivial : ∀ I : LieIdeal ℂ g, (∀ h ∈ cartan, h ∈ I → h = 0) → I = ⊥

/-- The `mu`-weight space `{v in V | forall h in cartan, h . v = mu(h) v}` of a `g`-module `V`
with respect to a Cartan subalgebra `h`. -/
def weightSpace {g : Type} [LieRing g] [LieAlgebra ℂ g] (h : LieSubalgebra ℂ g)
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    (μ : Module.Dual ℂ h) : Submodule ℂ V :=
  ⨅ x : h, LinearMap.ker (LieModule.toEnd ℂ g V (x : g) - μ x • LinearMap.id)

/-- An integrable representation `V` of a complex Kac-Moody Lie algebra `(g, R)` (Kac,
Section 3.6): `V` is spanned by its `R.cartan`-weight spaces and every Chevalley generator
`e i` and `f i` acts locally nilpotently on `V`. -/
def IsIntegrableModule {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {g : Type} [LieRing g] [LieAlgebra ℂ g] (R : KacMoodyRealization A g)
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] : Prop :=
  (⨆ μ : Module.Dual ℂ R.cartan, weightSpace R.cartan V μ) = ⊤ ∧
  (∀ (i : Fin n) (v : V), ∃ k : ℕ, ((LieModule.toEnd ℂ g V (R.e i)) ^ k) v = 0) ∧
  (∀ (i : Fin n) (v : V), ∃ k : ℕ, ((LieModule.toEnd ℂ g V (R.f i)) ^ k) v = 0)

/-- Equality of formal characters `ch(V) = ch(W)` (Kac, Section 9.1): all weight spaces of `V`
and `W` are finite-dimensional over `C` and have equal dimension at every weight `mu`. -/
def HasSameCharacter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {g : Type} [LieRing g] [LieAlgebra ℂ g] (R : KacMoodyRealization A g)
    (V W : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W] : Prop :=
  (∀ μ : Module.Dual ℂ R.cartan, Module.Finite ℂ (weightSpace R.cartan V μ)) ∧
  (∀ μ : Module.Dual ℂ R.cartan, Module.Finite ℂ (weightSpace R.cartan W μ)) ∧
  (∀ μ : Module.Dual ℂ R.cartan,
    Module.finrank ℂ (weightSpace R.cartan V μ) = Module.finrank ℂ (weightSpace R.cartan W μ))

/-- Must every integrable complex representation `V` of a complex affine Kac-Moody Lie algebra
`g` with the same formal character as the adjoint representation of `g` be isomorphic to `g`
as a `g`-module? -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsAffineGCM A →
    ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] (R : KacMoodyRealization A g),
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V],
      IsIntegrableModule R V →
      HasSameCharacter R V g →
      Nonempty (V ≃ₗ⁅ℂ, g⁆ g) := by
  sorry

end OMA.S_mo_440009
