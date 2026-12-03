import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Combinatorics for the action of Virasoro / Kac–Schwarz operators: partition polynomials of free probability theory

Source: https://mathoverflow.net/questions/412573

The question asks for combinatorial models for the polynomials expressing the free cumulants
in terms of the free moments. We give a signed model using ordered rooted trees.

Let $A(X)=1+\sum_{j\ge 1}m_j X^j$, and let $O$ be the compositional inverse of $XA(X)$.
The free cumulant series in the question is $X/O(X)=A(O(X))$. The quotient is expressed
using substitution so that it makes sense over any commutative ring.

A diagram of degree $n>0$ is a plane tree with $n$ leaves. Its root has $j\ge 1$
children and contributes $m_j$. Every other branching vertex with $j+1\ge 2$
children contributes $-m_j$. Leaves contribute 1. The empty diagram contributes
the constant term 1. The finite sum below enumerates diagrams using height and arity
bounds. Indeed, a subtree below the root with $n$ or fewer leaves has height
at most $n-1$ and at most $n$ children at each vertex.
Taking the moments to be independent indeterminates gives the full partition polynomials.
The homogeneous convention in the post is obtained by replacing each positive-index moment
`m j` by `u ^ (j - 1) * m j` and multiplying the sum by `u`. The moment indices
of a diagram add to its leaf count, so a diagram with `k` weighted vertices in
degree `n` acquires the factor `u ^ (n + 1 - k)`.
-/

namespace OMA.S_mo_412573

open scoped BigOperators
open PowerSeries

/-- Plane trees of height at most `h`, with branch arities from 2 to `b + 1`. -/
def PlaneTree (b : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Unit ⊕ (Σ k : Fin b, Fin (k.val + 2) → PlaneTree b h)

instance instFintypePlaneTree (b : ℕ) : (h : ℕ) → Fintype (PlaneTree b h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => by
    letI := instFintypePlaneTree b h
    exact inferInstanceAs (Fintype (Unit ⊕ (Σ k : Fin b, Fin (k.val + 2) → PlaneTree b h)))

/-- The number of leaves of a plane tree. -/
def PlaneTree.leaves {b : ℕ} : (h : ℕ) → PlaneTree b h → ℕ
  | 0, _ => 1
  | _h + 1, Sum.inl _ => 1
  | h + 1, Sum.inr ⟨_, children⟩ => ∑ i, leaves h (children i)

/-- A non-root branch with `j + 1` children has weight `-m j`. -/
def PlaneTree.weight {R : Type*} [CommRing R] (m : ℕ → R) {b : ℕ} :
    (h : ℕ) → PlaneTree b h → R
  | 0, _ => 1
  | _h + 1, Sum.inl _ => 1
  | h + 1, Sum.inr ⟨k, children⟩ => -m (k.val + 1) * ∏ i, weight m h (children i)

/-- An empty diagram or a special root with its ordered subtrees. -/
def Diagram (b : ℕ) : Type :=
  Unit ⊕ (Σ k : Fin b, Fin (k.val + 1) → PlaneTree b b)

instance (b : ℕ) : Fintype (Diagram b) :=
  inferInstanceAs (Fintype (Unit ⊕ (Σ k : Fin b, Fin (k.val + 1) → PlaneTree b b)))

/-- The empty diagram has degree zero. Other diagrams are graded by their leaves. -/
def Diagram.leaves {b : ℕ} : Diagram b → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨_, children⟩ => ∑ i, PlaneTree.leaves b (children i)

/-- The root with `j` children contributes `m j`, with the subtree weights unchanged. -/
def Diagram.weight {R : Type*} [CommRing R] (m : ℕ → R) {b : ℕ} : Diagram b → R
  | Sum.inl _ => 1
  | Sum.inr ⟨k, children⟩ => m (k.val + 1) * ∏ i, PlaneTree.weight m b (children i)

/-- The free moment series with constant coefficient 1. -/
def normalizedMoments {R : Type*} [CommRing R] (m : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun
    | 0 => 1
    | j + 1 => m (j + 1)

/-- The compositional inverse of the shifted free moment series. -/
noncomputable def inverseMomentSeries {R : Type*} [CommRing R] (m : ℕ → R) : PowerSeries R :=
  (X * normalizedMoments m).substInvOfIsUnit
    (by simp [coeff_succ_X_mul, normalizedMoments])

/-- The free cumulant series, including its constant coefficient 1. -/
noncomputable def freeCumulantSeries {R : Type*} [CommRing R] (m : ℕ → R) : PowerSeries R :=
  (normalizedMoments m).subst (inverseMomentSeries m)

/-- Every free moment partition polynomial is the weighted sum of the degree-matched diagrams. -/
theorem main : ∀ {R : Type*} [CommRing R] (m : ℕ → R) (n : ℕ),
    PowerSeries.coeff n (freeCumulantSeries m) =
      ∑ t : Diagram n, if t.leaves = n then t.weight m else 0 := by sorry

end OMA.S_mo_412573
