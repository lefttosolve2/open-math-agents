import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A smaller general upper bound for integral polytopes of given genus

Source: https://mathoverflow.net/questions/498549
Credit: @kent234535

This addresses the first displayed question about a better general upper
bound for N(n,k). The separate question about conjectural asymptotics or
generating series is outside this statement.

The normalization hypothesis isolates the box theorem used in the post.
If L is the stated integral side length, use B = L+1 lattice coordinate
values to include both endpoints (a translation of a box of side length L
can use at most L+1 integer coordinate values in each direction).
For dimension n=d+1 the bound is (1+B²)^(B^d), replacing a power-set
bound of 2^(B^(d+1)) on the same grid. The former is strictly smaller
for B≥5 and its logarithm is O(B^(n-1) log B), for arbitrary n.
-/

namespace OMA.S_mo_498549

open Set

abbrev RealPoint (n : ℕ) := Fin n → ℝ
abbrev IntPoint (n : ℕ) := Fin n → ℤ
abbrev GridPoint (n B : ℕ) := Fin n → Fin B

noncomputable def castPoint {n : ℕ} (x : IntPoint n) : RealPoint n := fun i => x i

noncomputable def gridPoint {n B : ℕ} (x : GridPoint n B) : RealPoint n := fun i => (x i).val

def IntegralPolytope (n k : ℕ) :=
  {P : Set (RealPoint n) //
    (∃ S : Finset (IntPoint n), P = convexHull ℝ (castPoint '' (S : Set (IntPoint n)))) ∧
    Nat.card {z : IntPoint n // castPoint z ∈ interior P} = k}

def integralEquivalent {n k : ℕ} (P Q : IntegralPolytope n k) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℤ) (b : IntPoint n), IsUnit A.det ∧
    Q.val = (fun x : RealPoint n => fun i => (∑ j : Fin n, (A i j : ℝ) * x j) + b i) '' P.val

abbrev Classes (n k : ℕ) := Quot (@integralEquivalent n k)

def inBox {n k : ℕ} (B : ℕ) (P : IntegralPolytope n k) : Prop :=
  ∃ S : Finset (GridPoint n B), P.val = convexHull ℝ (gridPoint '' (S : Set (GridPoint n B)))

def normalized (n k B : ℕ) : Prop :=
  ∀ P : IntegralPolytope n k, ∃ Q : IntegralPolytope n k, inBox B Q ∧ integralEquivalent P Q

def side (n k : ℕ) : ℕ := n * n.factorial * k * (7 * (k + 1)) ^ (n * 2 ^ (n + 1))

theorem main :
    (∀ d k B : ℕ, normalized (d+1) k B →
      Finite (Classes (d+1) k) ∧ Nat.card (Classes (d+1) k) ≤ (1+B^2) ^ (B^d)) ∧
    (∀ d k : ℕ, normalized (d+1) k (side (d+1) k + 1) →
      Nat.card (Classes (d+1) k) ≤ (1+(side (d+1) k + 1)^2) ^ ((side (d+1) k + 1)^d)) ∧
    (∀ d B : ℕ, 5 ≤ B → (1+B^2) ^ (B^d) < 2 ^ (B^(d+1))) := by
  sorry

end OMA.S_mo_498549
