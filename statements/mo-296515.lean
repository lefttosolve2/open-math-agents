import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Set.Card

/-!
# Reciprocity for multi-parameter Ehrhart polynomials

Source: https://mathoverflow.net/questions/296515

Each lattice polytope is the real convex hull of a nonempty finite set of integer
vectors. The polynomial is supplied by the Bernstein–McMullen theorem used in the
question, with its total degree bound by the ambient dimension.

Choose a lattice point from each generating set and translate it to the origin.
For an integer vector `k`, stage `r ≥ 1` uses nonnegative Minkowski coefficients
`kᵢ + r max(0, −kᵢ)`. The initial stage is empty. A lattice point that first
enters at stage `j + 1` contributes one signed copy for each `j`-element subset
of an `n`-element set, with sign `(−1)^j`. The count uses the first `n + 1` stages.
-/

namespace OMA.S_mo_296515

open scoped BigOperators

def latticeCast {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i => z i

def polytope {n : ℕ} (V : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (latticeCast '' (V : Set (Fin n → ℤ)))

/-- Lattice points in the Minkowski sum of the dilated, translated polytopes. -/
def latticePoints {m n : ℕ} (V : Fin m → Finset (Fin n → ℤ))
    (a : Fin m → Fin n → ℤ) (b : Fin m → ℕ) : Set (Fin n → ℤ) :=
  {z | ∃ x : Fin m → Fin n → ℝ, (∀ i, x i ∈ polytope (V i)) ∧
    latticeCast z = ∑ i, (b i : ℝ) • (x i - latticeCast (a i))}

def sample {m : ℕ} (k : Fin m → ℤ) (r : ℕ) : Fin m → ℕ :=
  fun i => (k i + (r : ℤ) * max 0 (-k i)).toNat

def stage {m n : ℕ} (V : Fin m → Finset (Fin n → ℤ))
    (a : Fin m → Fin n → ℤ) (k : Fin m → ℤ) : ℕ → Set (Fin n → ℤ)
  | 0 => ∅
  | r + 1 => latticePoints V a (sample k (r + 1))

def entryLayer {m n : ℕ} (V : Fin m → Finset (Fin n → ℤ))
    (a : Fin m → Fin n → ℤ) (k : Fin m → ℤ) (j : ℕ) : Set (Fin n → ℤ) :=
  stage V a k (j + 1) \ stage V a k j

theorem main :
    ∀ (m n : ℕ) (V : Fin m → Finset (Fin n → ℤ)),
    (∀ i, (V i).Nonempty) →
    ∀ (p : MvPolynomial (Fin m) ℚ), p.totalDegree ≤ n →
    (∀ b : Fin m → ℕ, p.eval (fun i => (b i : ℚ)) =
      ((latticePoints V 0 b).ncard : ℚ)) →
    ∃ a : Fin m → Fin n → ℤ, (∀ i, a i ∈ V i) ∧
      ∀ k : Fin m → ℤ,
        Monotone (stage V a k) ∧ (∀ j, (entryLayer V a k j).Finite) ∧
        p.eval (fun i => (k i : ℚ)) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((entryLayer V a k j).ncard : ℚ) := by sorry

end OMA.S_mo_296515
