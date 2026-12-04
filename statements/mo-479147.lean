import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.BigOperators.Ring.List

/-!
MathOverflow 479147, by Tom Copeland, asks how to read the Laurent inverse
coefficients from the trees in the Jones--Yeats Dyson--Schwinger equation
`D = 1 - t B₊(D⁻¹)`.

Writing `T = 1-D` gives `T = t B₊(1 + T + T² + ⋯)`. Before collecting
isomorphic unordered trees, a term is a plane tree: each of the ordered
factors in `T^j` supplies one child of a root of degree `j`. Thus summing
over plane trees retains the multiplicities in the nonplane expansion.
The preorder list of child counts uniquely represents a plane forest.
-/

namespace OMA.S_mo_479147

open PowerSeries

/-- A nonempty ordered forest is its first tree and the remaining trees;
the first tree itself is a root grafted onto its ordered child forest. -/
inductive PlaneForest
  | empty
  | node (children siblings : PlaneForest)

def roots : PlaneForest → ℕ
  | .empty => 0
  | .node _ siblings => roots siblings + 1

def preorder : PlaneForest → List ℕ
  | .empty => []
  | .node children siblings => roots children :: (preorder children ++ preorder siblings)

/-- All preorder words for a plane forest with `n` vertices and `k` roots. -/
def forests : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | n + 1, k + 1 => (List.range (n + 1)).flatMap fun j =>
      (forests n (k + j)).map (j :: ·)

variable {R : Type*} [CommRing R]

/-- Product of the ordinary vertex weights in preorder. -/
def weight (a : ℕ → R) (w : List ℕ) : R := (w.map a).prod

/-- Sum of ordinary weights of the forests below a root with `k` children. -/
def forestWeight (a : ℕ → R) (n k : ℕ) : R :=
  ((forests n k).map (weight a)).sum

/-- In an `n+1`-vertex tree, the root of degree `j` contributes `a (j+1)`;
every non-root vertex of degree `d` contributes `a d`. -/
def inverseTreeWeight (a : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), a (j + 1) * forestWeight a n j

/-- Writing `f(z)=z A(1/z)` and `g(z)=z B(1/z)`, the substitution
`U(t)=1/g(1/t)` satisfies `B U=t`. The equation `f(g(z))=z` is
`B A(U)=1`. This expresses inversion at infinity in ordinary power series. -/
def LaurentInverse (A B : PowerSeries R) : Prop :=
  ∃ U : PowerSeries R, constantCoeff U = 0 ∧ B * U = X ∧ B * A.subst U = 1

/-- Enumerating the Dyson--Schwinger trees once each before forgetting order,
the Laurent inverse has leading coefficient `1/a₀` and coefficient `b_(n+1)`
equal to the negative root-shifted tree sum divided by `a₀`. The products
in the conclusion express the same equalities over any commutative ring. -/
theorem main :
    (∀ n k, (forests n k).Nodup ∧
      ∀ w, w ∈ forests n k ↔ w.length = n ∧
        ∃! f : PlaneForest, roots f = k ∧ preorder f = w) ∧
    ∀ (R : Type*) [CommRing R] (A B : PowerSeries R), LaurentInverse A B →
      constantCoeff A * constantCoeff B = 1 ∧
      ∀ n, constantCoeff A * coeff (n + 1) B =
        -inverseTreeWeight (fun j => coeff j A) n := by
  sorry

end OMA.S_mo_479147
