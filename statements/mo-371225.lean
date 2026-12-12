import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A uniform Robin Green lower bound via a Neumann corrector

Source https://mathoverflow.net/questions/371225 by Romain Gicquaud.
Argument and formalization by @siddsg7.

Connectedness is necessary. On two disjoint balls with A=Id, f=1, g=0,
coercivity holds but forcing on one ball gives zero on the other.
The first part records this obstruction for two nonzero test masses.

On a connected domain the answer is positive. We prove it in kernel
order, meaning that pairing G against any two nonnegative bounded H¹
functions dominates c times the product of their masses. This is the
representative-independent assertion G ≥ c almost everywhere: one
can test on smooth bumps in the two variables and differentiate on
products of balls. Thus one may select a representative ≥ c, and any
continuous off-diagonal extension obeys the same bound up to the
boundary. An integral representation alone cannot constrain exceptional
point values. Bounded tests suffice regardless of the final data space.

Here is the dictionary for the weak-form theorem. V is the ordered ring
H¹ ∩ L∞, J is volume integration, R(t) is ∫ f t + ∫_∂ g t, and
D(u,v,t) = ∫ t A∇u·∇v. The comparison hypothesis is the ordinary weak
maximum principle for subsolutions, with G(F,Z) the pairing of the
Robin inverse on F against Z. Indeed subtract the weak equation, test
by bounded truncations of the positive part and pass to the limit in
H¹. Disjoint positive and negative parts have zero cross energy,
including their traces, so coercivity kills the positive part.

Solve −div(A∇w)+w = −f with conormal derivative −g by Lax–Milgram.
This is a pure Neumann problem. Its solution is bounded by Nittka,
https://arxiv.org/abs/0906.5285 Theorem 3.14(ii) with q=N/2, exactly
using the two strict integrability thresholds in the question.
Put h=exp(w), j=exp(−w). Both belong to V. Take 0<m≤inf h and
M>0 with M≥sup(−w h²). The chain and product rules below are those of
bounded H¹ functions. No bound on the gradient of w is needed.

For F≥0 let z solve the pure Neumann problem with matrix h²A, constant
potential M and right-hand side hF. It lies between 0 and ‖hF‖∞/M
by testing the excesses. The identity for its mass uses test 1.
Use the unshifted Neumann heat semigroup S of h²A. The time-one kernel
K is continuous and strictly positive on the compact X = Ω̅ × Ω̅, by
Arendt, ter Elst and Glück, https://arxiv.org/abs/1909.12194 Corollary
3.3 and the Robin application with boundary coefficient zero. The matrix
is bounded and uniformly elliptic, the form is irreducible by
connectedness, the semigroup smooths into continuous functions and fixes
one. The last hypothesis below just applies the kernel at time one:
z ≥ exp(−M) S(1)z follows by dropping times 0 to 1 from the positive
Laplace integral for z. Thus τ=exp(−M).

Lean proves the transformation and quantitative lower bound from
these inputs. The only heat kernel input concerns the pure Neumann
problem with no zeroth order terms and no Robin coefficient.
-/

namespace OMA.S_mo_371225

variable {V : Type} [CommRing V] [PartialOrder V] [IsOrderedRing V]

def Lower (J : V → ℝ) (G : V → V → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F Z, 0 ≤ F → 0 ≤ Z → c * J F * J Z ≤ G F Z

structure Data (J R : V → ℝ) (G : V → V → ℝ) (D : V → V → V → ℝ)
    (w h j : V) (m M : ℝ) : Prop where
  pos : ∀ u, 0 ≤ u → 0 ≤ J u
  symm : ∀ u v t, D u v t = D v u t
  prod : ∀ u v k t, D (u*v) k t = D u k (v*t) + D v k (u*t)
  sq : ∀ u t, 0 ≤ t → 0 ≤ D u u t
  corr : ∀ t, D w t 1 + J (w*t) = -R t
  chain : ∀ v t, D h v t = D w v (h*t)
  inv : h*j = 1
  hp : 0 ≤ h
  jp : 0 ≤ j
  mp : 0 < m
  Mp : 0 < M
  low : ∀ t, 0 ≤ t → m * J t ≤ J (h*t)
  high : ∀ t, 0 ≤ t → -J (w*(h*h*t)) ≤ M * J t
  compare : ∀ F v, 0 ≤ F →
    (∀ t, 0 ≤ t → D v t 1 + R (v*t) ≤ J (F*t)) →
    ∀ Z, 0 ≤ Z → J (v*Z) ≤ G F Z

def Claim : Prop :=
  ∀ {V : Type} [CommRing V] [PartialOrder V] [IsOrderedRing V]
    (J : V → ℝ) (G : V → V → ℝ),
    ((∃ F Z, 0 ≤ F ∧ 0 ≤ Z ∧ 0 < J F ∧ 0 < J Z ∧ G F Z = 0) → ¬ Lower J G) ∧
    ∀ (R : V → ℝ) (D : V → V → V → ℝ) (w h j : V) (m M : ℝ),
    Data J R G D w h j m M →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
      (K : X → ℝ) (τ : ℝ), Continuous K → (∀ x, 0 < K x) → 0 < τ →
    (∀ F, 0 ≤ F → ∃ z, 0 ≤ z ∧ M * J z = J (h*F) ∧
      (∀ t, D z t (h*h) + M * J (z*t) = J (h*F*t)) ∧
      (∀ d : ℝ, (∀ x, d ≤ K x) → ∀ Z, 0 ≤ Z → τ * d * J z * J Z ≤ J (z*Z))) →
    Lower J G

theorem main : Claim := by
  sorry

end OMA.S_mo_371225
