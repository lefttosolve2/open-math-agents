import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polynomial-Count Representation Spaces of Quadratic Algebras and Koszul Duality

Source: https://mathoverflow.net/questions/471756 (Alexander Chervov, Question 2, first part)

For a finitely generated homogeneous quadratic algebra `A` defined over `Z` (with split relation
lattice `R <= V tensor V` so that `A_2` is torsion-free and its quadratic dual
`A^! = T(V*) / (R^perp)` commutes with base change to `C` and to `F_p`), call `A` polynomial count
if for every matrix size `n >= 1` there exist `P in Q[X]` and `p_0` such that for every prime
`p >= p_0`, the number of `F_p`-algebra homomorphisms `A tensor F_p -> M_n(F_p)` equals `P(p)`.
Question 2 (first part) asks whether every polynomial-count (Koszul) quadratic algebra `A` has a
polynomial-count Koszul dual `A^!`.
-/

namespace OMA.S_mo_471756

/-- Presentation of a finitely generated homogeneous quadratic algebra on `numGen` generators over
`Z`, given by its degree-`2` relation submodule `rel` in `Z^{numGen x numGen}`. -/
structure QuadraticAlgebra where
  numGen : ℕ
  rel : Submodule ℤ (Fin numGen × Fin numGen → ℤ)

/-- Splitness (degree-`2` flatness) of a quadratic presentation over `Z`: the relation submodule is
a direct summand of `Z^{numGen x numGen}`, ensuring that orthogonal duality commutes with base
change to every field. -/
def IsSplitQuadratic (A : QuadraticAlgebra) : Prop :=
  ∃ S : Submodule ℤ (Fin A.numGen × Fin A.numGen → ℤ), IsCompl A.rel S

/-- Orthogonal complement `R^perp` in `(Z^{m x m})* = Z^{m x m}` under the canonical pairing
`<r, alpha> = sum_{i, j} r(i, j) * alpha(i, j)`. -/
def orthogonalRel {m : ℕ} (R : Submodule ℤ (Fin m × Fin m → ℤ)) :
    Submodule ℤ (Fin m × Fin m → ℤ) :=
  ⨅ r ∈ R, LinearMap.ker (∑ ij : Fin m × Fin m, r ij • LinearMap.proj ij)

/-- Quadratic (Koszul) dual presentation `A^! = T(V*) / (R^perp)`. -/
def koszulDual (A : QuadraticAlgebra) : QuadraticAlgebra :=
  { numGen := A.numGen, rel := orthogonalRel A.rel }

/-- Homogeneous degree-`2` element `sum_{i, j} r(i, j) * x_i * x_j` in `FreeAlgebra K (Fin m)`. -/
def quadElem {m : ℕ} (K : Type) [CommRing K] (r : Fin m × Fin m → ℤ) : FreeAlgebra K (Fin m) :=
  ∑ ij : Fin m × Fin m, (r ij : K) • (FreeAlgebra.ι K ij.1 * FreeAlgebra.ι K ij.2)

/-- Defining homogeneous degree-`2` relation of `A` over a commutative ring `K`. -/
def quadRel (A : QuadraticAlgebra) (K : Type) [CommRing K] :
    FreeAlgebra K (Fin A.numGen) → FreeAlgebra K (Fin A.numGen) → Prop :=
  fun x y => ∃ r ∈ A.rel, x = quadElem K r ∧ y = 0

/-- Base-changed associative unital quadratic `K`-algebra `A_K = T_K(K^{numGen}) / (R_K)`. -/
abbrev QuadraticAlg (A : QuadraticAlgebra) (K : Type) [CommRing K] : Type :=
  RingQuot (quadRel A K)

/-- The `a`-th degree-`1` generator of `QuadraticAlg A K`. -/
def quadGen (A : QuadraticAlgebra) (K : Type) [CommRing K] (a : Fin A.numGen) :
    QuadraticAlg A K :=
  RingQuot.mkAlgHom K (quadRel A K) (FreeAlgebra.ι K a)

/-- Base-changed degree-`2` relation subspace `R_K <= K^{numGen x numGen}`. -/
def relSubspace (A : QuadraticAlgebra) (K : Type) [CommRing K] :
    Submodule K (Fin A.numGen × Fin A.numGen → K) :=
  Submodule.span K
    ((fun (r : Fin A.numGen × Fin A.numGen → ℤ) ij => (r ij : K)) '' (A.rel : Set _))

/-- Word obtained from `w : Fin d -> Fin m` by placing `ab.1, ab.2` in positions `i, i + 1`. -/
def spliceWord {m d : ℕ} (i : ℕ) (w : Fin d → Fin m) (ab : Fin m × Fin m) (j : Fin d) : Fin m :=
  if j.1 = i then ab.1 else if j.1 = i + 1 then ab.2 else w j

/-- Degree-`d` Koszul coalgebra component `C_d(A_K) = bigcap_{i=0}^{d-2} V^i tensor R_K tensor
V^{d-2-i}` inside `V_K^{tensor d}`. -/
def koszulCoalg (A : QuadraticAlgebra) (K : Type) [CommRing K] (d : ℕ) :
    Submodule K ((Fin d → Fin A.numGen) → K) :=
  ⨅ (i : ℕ) (_ : i + 1 < d) (w : Fin d → Fin A.numGen),
    Submodule.comap
      (LinearMap.pi fun ab : Fin A.numGen × Fin A.numGen =>
        LinearMap.proj (spliceWord i w ab))
      (relSubspace A K)

/-- Degree-`d` term `K_d(A_K) = A_K tensor_K C_d(A_K)` of the right Koszul complex of `A_K`. -/
def koszulChain (A : QuadraticAlgebra) (K : Type) [CommRing K] (d : ℕ) :
    Submodule K ((Fin d → Fin A.numGen) → QuadraticAlg A K) :=
  ⨅ u : QuadraticAlg A K →ₗ[K] K,
    Submodule.comap (LinearMap.compLeft u (Fin d → Fin A.numGen)) (koszulCoalg A K d)

/-- Differential `d_{k+1} : K_{k+1}(A_K) -> K_k(A_K)` of the right Koszul complex of `A_K`. -/
def koszulDiff (A : QuadraticAlgebra) (K : Type) [CommRing K] (k : ℕ)
    (φ : (Fin (k + 1) → Fin A.numGen) → QuadraticAlg A K)
    (w : Fin k → Fin A.numGen) : QuadraticAlg A K :=
  ∑ a : Fin A.numGen, φ (Fin.cons a w) * quadGen A K a

/-- Koszulness of `A_K` over a field `K`: acyclicity of the Koszul complex `K_*(A_K)` in all
positive homological degrees `k + 1 >= 1`. -/
def IsKoszulOver (A : QuadraticAlgebra) (K : Type) [Field K] : Prop :=
  ∀ k : ℕ, ∀ φ ∈ koszulChain A K (k + 1),
    koszulDiff A K k φ = 0 →
    ∃ ψ ∈ koszulChain A K (k + 2), koszulDiff A K (k + 1) ψ = φ

/-- Space of `n x n` matrix representations of `A` over a commutative ring `K`. -/
abbrev RepSpace (A : QuadraticAlgebra) (K : Type) [CommRing K] (n : ℕ) : Type :=
  QuadraticAlg A K →ₐ[K] Matrix (Fin n) (Fin n) K

/-- Polynomial-count property for the representation spaces of `A`: for every `n >= 1`, there exist
a polynomial `P in Q[X]` and a threshold `p_0` such that `|Rep_n(A)(F_p)| = P(p)` for all primes
`p >= p_0`. -/
def HasPolynomialCount (A : QuadraticAlgebra) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (P : Polynomial ℚ) (p₀ : ℕ),
      ∀ p : ℕ, p.Prime → p₀ ≤ p →
        (Nat.card (RepSpace A (ZMod p) n) : ℚ) = P.eval (p : ℚ)

/-- Is the polynomial-count property of the `n x n` `F_p`-matrix representation spaces of a
quadratic (Koszul) algebra preserved by Koszul duality `A |-> A^!`? -/
theorem main :
    ∀ A : QuadraticAlgebra,
      IsSplitQuadratic A →
      IsKoszulOver A ℂ →
      HasPolynomialCount A →
      HasPolynomialCount (koszulDual A) := by
  sorry

end OMA.S_mo_471756
