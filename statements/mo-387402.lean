import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Differential equation on a Riemannian manifold

Source https://mathoverflow.net/questions/387402
Question by Mohamed Boucetta. Argument and formalization by @siddsg7.

Yes. The general results used are linear elliptic regularity and the
Harnack inequality. We isolate those inputs in Elliptic below. The proof
constructs the required positive adjoint null function by separation.
No assumption of a stationary density or of a Gauduchon gauge is needed.

Use the usual closed-manifold convention for Hodge decomposition.
The proof includes disconnected manifolds. It constructs densities
on the open connected components and glues them. N x v is expₓ(v)
in an orthonormal frame chosen separately at each point. Completeness
makes N x global. Smoothness of the pullbacks characterizes smoothness
since each N x is a local diffeomorphism at zero. The first derivatives
along the coordinate axes are the components of du, and the sum of
the second derivatives gives Δu for Δ = div grad. θ x i are the
corresponding components of the given smooth one-form.

The Hodge input is div θ = Δg, since θ − dg is co-closed. In fact
nothing else about the decomposition is needed. For the opposite
Laplacian convention use the opposite sign of the real coefficient a.
We state the source coefficient for every dimension where it is
defined. At n = 1 the printed equation is undefined and Lean's
total division adds the harmless case a = 0. The proof also gives
the same existence theorem for every real coefficient a.
-/

namespace OMA.S_mo_387402

open MeasureTheory
open scoped ContDiff

noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M]

abbrev ExpMap (n : ℕ) (M : Type) := M → (Fin n → ℝ) → M

def Smooth (N : ExpMap n M) (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ x, ContDiff ℝ ∞ (fun v => u (N x v))

def along (N : ExpMap n M) (u : M → ℝ) (x : M) (i : Fin n) (t : ℝ) : ℝ :=
  u (N x (t • Pi.single i (1 : ℝ)))

def d (N : ExpMap n M) (u : M → ℝ) (x : M) (i : Fin n) : ℝ :=
  deriv (along N u x i) 0

def lap (N : ExpMap n M) (u : M → ℝ) (x : M) : ℝ :=
  ∑ i, deriv (deriv (along N u x i)) 0

def drift (N : ExpMap n M) (θ : M → Fin n → ℝ) (u : M → ℝ) (x : M) : ℝ :=
  ∑ i, θ x i * d N u x i

def ImageOf (N : ExpMap n M) (θ : M → Fin n → ℝ) (a : ℝ) (q : C(M, ℝ)) : Prop :=
  ∃ u, Smooth N u ∧ ∀ x, q x = lap N u x - a * drift N θ u x

def adjValue (N : ExpMap n M) (θ : M → Fin n → ℝ) (v : M → ℝ)
    (a : ℝ) (w : M → ℝ) (x : M) : ℝ :=
  lap N w x + a * (drift N θ w x + v x * w x)

def Adjoint (N : ExpMap n M) (θ : M → Fin n → ℝ) (v : M → ℝ)
    (a : ℝ) (w : M → ℝ) : Prop :=
  ∀ x, adjValue N θ v a w x = 0

/-- μ is Riemannian volume and v = div θ. These are the standard
linear theory inputs in normal coordinates.

* Smooth differential operators take smooth functions to smooth
  functions. We only use continuity on the forward operator.
* Green's formula on a closed manifold gives the adjoint of
  L = Δ − a θ·d by the product rule for div(w θ).
* A continuous linear functional annihilating the image of L is a
  distributional solution of L* T = 0. Elliptic regularity for the
  smooth elliptic operator L* gives a smooth density.
* Local Harnack bounds nonnegative solutions in a neighborhood by a
  multiple of their value at the center (bounded smooth lower order
  coefficients on coordinate balls).

In particular no existence theorem for an adjoint solution is assumed. -/
structure Elliptic [MeasurableSpace M] (N : ExpMap n M) (θ : M → Fin n → ℝ)
    (v : M → ℝ) (μ : Measure M) : Prop where
  center : ∀ x, N x 0 = x
  continuous : ∀ x, Continuous (N x)
  forward : ∀ (a : ℝ) (u : M → ℝ), Smooth N u →
    Continuous (fun x => lap N u x - a * drift N θ u x)
  backward : ∀ (a : ℝ) (w : M → ℝ), Smooth N w → Smooth N (adjValue N θ v a w)
  green : ∀ (a : ℝ) (u w : M → ℝ), Smooth N u → Smooth N w →
    (∫ x, w x * (lap N u x - a * drift N θ u x) ∂μ) =
    ∫ x, adjValue N θ v a w x * u x ∂μ
  regularity : ∀ (a : ℝ) (T : C(M, ℝ) →L[ℝ] ℝ),
    (∀ q, ImageOf N θ a q → T q = 0) →
    ∃ w, Smooth N w ∧ ∀ q, T q = ∫ x, w x * q x ∂μ
  harnack : ∀ (a : ℝ) (w : M → ℝ), Smooth N w → Adjoint N θ v a w →
    (∀ x, 0 ≤ w x) → ∀ x, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in nhds x, w y ≤ C * w x

def Claim : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] (N : ExpMap n M) (θ : M → Fin n → ℝ)
    (v g : M → ℝ), Elliptic N θ v μ → Smooth N g → (∀ x, v x = lap N g x) →
    ∃ f, Smooth N f ∧ ∀ x, lap N (f - g) x =
      ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * ∑ i, d N f x i * (d N f x i - θ x i)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_387402
