import Mathlib

/-!
# Estimates for solution to linear elliptic equations

Source: https://mathoverflow.net/questions/473972
Credit: @bufoproover

Let n be a positive integer and let A be a constant real symmetric n by n
matrix, with rows and columns indexed from 0 through n − 1. The uniform
ellipticity bounds λ ≤ A ≤ Λ mean that 0 < λ ≤ Λ and
λ‖v‖² ≤ ⟨Av, v⟩ ≤ Λ‖v‖² for every v in ℝⁿ.

Take the weak equation div(A∇u) = 0 on ℝⁿ. A real-valued function u belongs
to W^{1,2}_{loc} if u and its weak gradient g are square-integrable on every
compact set. The weak gradient is defined by integration by parts against
every smooth compactly supported real test function φ in every constant
direction v. The weak equation says that the Lebesgue integral of
⟨Ag, ∇φ⟩ is zero for every such φ.

Let S₁ be the unit sphere centered at the origin and let dσ be ordinary
Euclidean surface measure, not normalized to a probability measure. In
the sphere integral, ∇u is the classical gradient of the smooth
representative supplied by elliptic regularity.

The question asks whether the following inequality holds in general:

  ∫_{S₁} ⟨A∇u, x⟩ ⟨Λ∇u − A∇u, x⟩ dσ ≥ 0.

The examples in the source suggest the affirmative. In particular, when
A is the identity and Λ = 1, the second factor vanishes.
-/

namespace OMA.S_mo_473972

open MeasureTheory
open scoped ContDiff

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothTest (n : ℕ) :=
  TestFunction (⊤ : TopologicalSpace.Opens (Ambient n)) ℝ ⊤

def IsLocL2WeakGradient {n : ℕ}
    (u : Ambient n → ℝ) (g : Ambient n → Ambient n) : Prop :=
  (∀ K : Set (Ambient n), IsCompact K →
    MemLp u 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K)) ∧
  (∀ (φ : SmoothTest n) (v : Ambient n),
    (∫ x, u x * inner ℝ (gradient (⇑φ) x) v ∂volume) =
      -(∫ x, φ x * inner ℝ (g x) v ∂volume))

theorem main : ∀
    (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (lam Λ : ℝ) (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (hell : ∀ v : Ambient n,
      lam * ‖v‖ ^ 2 ≤ inner ℝ (Matrix.toEuclideanLin A v) v ∧
      inner ℝ (Matrix.toEuclideanLin A v) v ≤ Λ * ‖v‖ ^ 2)
    (u : Ambient n → ℝ) (g : Ambient n → Ambient n)
    (hg : IsLocL2WeakGradient u g)
    (heq : ∀ φ : SmoothTest n,
      (∫ x, inner ℝ (Matrix.toEuclideanLin A (g x)) (gradient (⇑φ) x)
        ∂volume) = 0)
    (uSmooth : Ambient n → ℝ) (hsmooth : ContDiff ℝ ∞ uSmooth)
    (hrep : u =ᵐ[volume] uSmooth),
    0 ≤ (∫ x : Metric.sphere (0 : Ambient n) 1,
      inner ℝ (Matrix.toEuclideanLin A (gradient uSmooth x.val)) x.val *
        inner ℝ
          (Λ • gradient uSmooth x.val -
            Matrix.toEuclideanLin A (gradient uSmooth x.val)) x.val
      ∂(Measure.toSphere (volume : Measure (Ambient n)))) := by
  sorry

end OMA.S_mo_473972
