import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Singling out irreducible components

Source: https://mathoverflow.net/questions/391224
Author: H A Helfgott

Let `V ⊆ 𝔸^n` be an affine variety defined by polynomial equations of total degree at most `D`,
and let `V₀` be an irreducible component of `V` of maximal dimension `d`. H A Helfgott asked
(in the updated question, after noting that `O(n D)` fails) whether there always exists an affine
variety `W` defined by equations of total degree `O(D^2)`, or `O(n D^2)`, such that `V ∩ W` has
`V₀` as its unique `d`-dimensional irreducible component. We formalize the weaker (more permissive)
`O(n D^2)` bound over `ℂ`.
-/

namespace OMA.S_mo_391224

/-- The affine zero locus in `k^n` of a set of multivariate polynomials. -/
def zeroLocus {k : Type*} [CommSemiring k] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) k)) : Set (Fin n → k) :=
  {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}

/-- An affine algebraic set in `k^n`. -/
def IsAlgebraicSet {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin n) k), V = zeroLocus F

/-- An affine algebraic set in `k^n` defined by polynomials of total degree at most `D`. -/
def DefinedInDegree {k : Type*} [CommSemiring k] {n : ℕ}
    (D : ℕ) (V : Set (Fin n → k)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin n) k),
    (∀ f ∈ F, f.totalDegree ≤ D) ∧ V = zeroLocus F

/-- A nonempty Zariski-irreducible affine algebraic set in `k^n`. -/
def IsIrredAlgebraic {k : Type*} [CommSemiring k] {n : ℕ}
    (Z : Set (Fin n → k)) : Prop :=
  Z.Nonempty ∧ IsAlgebraicSet Z ∧
    ∀ V₁ V₂ : Set (Fin n → k), IsAlgebraicSet V₁ → IsAlgebraicSet V₂ →
      Z ⊆ V₁ ∪ V₂ → Z ⊆ V₁ ∨ Z ⊆ V₂

/-- An irreducible component (maximal irreducible algebraic subset) of `V ⊆ k^n`. -/
def IsIrredComponent {k : Type*} [CommSemiring k] {n : ℕ}
    (Z V : Set (Fin n → k)) : Prop :=
  IsIrredAlgebraic Z ∧ Z ⊆ V ∧
    ∀ Z' : Set (Fin n → k), IsIrredAlgebraic Z' → Z ⊆ Z' → Z' ⊆ V → Z' = Z

/-- Existence of a strictly increasing chain of `d + 1` irreducible algebraic subsets of `V`. -/
def HasIrredChain {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) (d : ℕ) : Prop :=
  ∃ C : Fin (d + 1) → Set (Fin n → k),
    (∀ i : Fin (d + 1), IsIrredAlgebraic (C i) ∧ C i ⊆ V) ∧ StrictMono C

/-- `V ⊆ k^n` has exact Zariski dimension `d`. -/
def HasAlgDim {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) (d : ℕ) : Prop :=
  HasIrredChain V d ∧ ∀ m : ℕ, HasIrredChain V m → m ≤ d

/-- `W` singles out `V₀` as the unique `d`-dimensional irreducible component of `V ∩ W`. -/
def SinglesOut {k : Type*} [CommSemiring k] {n : ℕ}
    (V V₀ W : Set (Fin n → k)) (d : ℕ) : Prop :=
  IsIrredComponent V₀ (V ∩ W) ∧
    ∀ Z : Set (Fin n → k), IsIrredComponent Z (V ∩ W) → HasAlgDim Z d → Z = V₀

/-- There exists an absolute constant `C` such that for every ambient dimension `n ≥ 1`, every
degree bound `D ≥ 1`, every affine algebraic set `V ⊆ ℂ^n` defined by polynomials of total degree
at most `D` of Zariski dimension `d`, and every `d`-dimensional irreducible component `V₀` of `V`,
some affine algebraic set `W ⊆ ℂ^n` defined by polynomials of total degree at most
`C * (n * D ^ 2 + 1)` singles out `V₀` as the unique `d`-dimensional irreducible component of
`V ∩ W`. -/
theorem main :
    ∃ C : ℕ, ∀ (n D d : ℕ) (V V₀ : Set (Fin n → ℂ)),
      1 ≤ n → 1 ≤ D →
      DefinedInDegree D V →
      HasAlgDim V d →
      IsIrredComponent V₀ V →
      HasAlgDim V₀ d →
      ∃ W : Set (Fin n → ℂ),
        DefinedInDegree (C * (n * D ^ 2 + 1)) W ∧
        SinglesOut V V₀ W d := by
  sorry

end OMA.S_mo_391224
