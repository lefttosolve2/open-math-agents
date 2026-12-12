import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Simultaneous dependence of the weighted p-Dirichlet solution on both data

Source: https://mathoverflow.net/questions/332041
Credit: superdave99 (question), @siddsg7 (argument and proof).

We use the weak formulation given in the question, in the more general
setting of a uniformly convex gradient space. Here is the dictionary
for the standard uniformly elliptic reading, 0 < c ≤ σ ≤ C a.e.,
1 < p < ∞, on the bounded planar domain of the question.

* X = W^{1,p}(Ω), V = W₀^{1,p}(Ω), F = L²(Ω).
* D is the gradient into G = L^p(Ω,σ dx;ℝ²), uniformly convex by
  Clarkson's theorem. The first estimate is Poincaré for zero-trace
  functions. The second is Cauchy-Schwarz for rhs(f,w) = ∫ f w and
  the planar Sobolev inequality on V, using extension by zero.
* The flux at z = Du acts by v ↦ ∫ σ |z|^(p-2) z·v, with zero
  integrand on z = 0. Its two norming properties are evaluation at
  z and Hölder's inequality. Its restriction to gradients of V is
  precisely the weak equation. Boundary data enter as u - g ∈ V.
* Convergence of loads in F and of lifts in X gives convergence of
  solutions in X. We use the existence assumed by the question.

The correct zero-trace test subtracts the difference of the boundary
lifts. A length bound between flux vectors does not give a signed
inequality after dotting with an arbitrary gradient. We avoid both
that step and any need to bound the boundary data in the sup norm.
-/

namespace OMA.S_mo_332041
open Filter Topology
noncomputable section

structure Problem (X G F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] where
  p : ℝ
  hp : 1 < p
  V : Submodule ℝ X
  D : X →L[ℝ] G
  rhs : F → X → ℝ
  K : ℝ
  hK : 0 ≤ K
  poincare : ∀ w ∈ V, ‖w‖ ≤ K * ‖D w‖
  forcing : ∀ f f' : F, ∀ w ∈ V, |rhs f w - rhs f' w| ≤ K * ‖f - f'‖ * ‖D w‖

variable {X G F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]

def Solves (P : Problem X G F) (f : F) (g u : X) : Prop :=
  u - g ∈ P.V ∧ ∃ L : G →ₗ[ℝ] ℝ,
    L (P.D u) = ‖P.D u‖ ^ (P.p - 1) * ‖P.D u‖ ∧
    (∀ v, |L v| ≤ ‖P.D u‖ ^ (P.p - 1) * ‖v‖) ∧
    ∀ w ∈ P.V, L (P.D w) = P.rhs f w

def General : Prop := ∀ (X G F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    [NormedAddCommGroup F] (P : Problem X G F)
    (f : F) (g u : X) (fn : ℕ → F) (gn un : ℕ → X),
    Solves P f g u → (∀ n, Solves P (fn n) (gn n) (un n)) →
    Tendsto fn atTop (𝓝 f) → Tendsto gn atTop (𝓝 g) → Tendsto un atTop (𝓝 u)

open MeasureTheory
open scoped ENNReal ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- We use the weighted measure for the gradient norm, equivalent to the
usual graph norm for uniformly positive bounded coefficients. -/
structure Region where
  Ω : Set Plane
  σ : Plane → ℝ≥0∞
  p : ℝ≥0∞
  hp : 1 < p.toReal
  hp' : 1 ≤ p

namespace Region
variable (A : Region)
instance instP : Fact (1 ≤ A.p) := ⟨A.hp'⟩
def dx : Measure Plane := volume.restrict A.Ω
def dσ : Measure Plane := A.dx.withDensity A.σ
abbrev Grad := Lp Plane A.p A.dσ
abbrev State := Lp ℝ A.p A.dx × A.Grad
abbrev Load := Lp ℝ 2 A.dx

/-- The graph of the gradient on W₀^{1,p}, by closure of compactly
supported smooth test functions in the product norm. We work on all
pairs for the ambient space, which also allows arbitrary Sobolev lifts. -/
def zeroTrace : Submodule ℝ A.State :=
  (Submodule.span ℝ {w : A.State | ∃ v : Plane → ℝ,
     ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ A.Ω ∧
     w.1 =ᵐ[A.dx] v ∧ w.2 =ᵐ[A.dσ] gradient v}).topologicalClosure

def loadPair (f : A.Load) (w : A.State) : ℝ :=
  ∫ x, f x * w.1 x ∂A.dx

def flux (z v : A.Grad) : ℝ :=
  ∫ x, ‖z x‖ ^ (A.p.toReal - 2) * inner ℝ (z x) (v x) ∂A.dσ

def Weak (f : A.Load) (g u : A.State) : Prop :=
  u - g ∈ A.zeroTrace ∧ ∀ w ∈ A.zeroTrace, A.flux u.2 w.2 = A.loadPair f w

/-- Standard analytic inputs, kept explicit. In order: Poincaré,
Cauchy-Schwarz with the planar Sobolev embedding, linearity of the
flux integral in the test field, the Lᵖ norm formula, and Hölder. -/
structure Estimates where
  K : ℝ
  hK : 0 ≤ K
  poincare : ∀ w ∈ A.zeroTrace, ‖w‖ ≤ K * ‖w.2‖
  forcing : ∀ f f' : A.Load, ∀ w ∈ A.zeroTrace,
    |A.loadPair f w - A.loadPair f' w| ≤ K * ‖f - f'‖ * ‖w.2‖
  add : ∀ z v w, A.flux z (v + w) = A.flux z v + A.flux z w
  smul : ∀ z (r : ℝ) v, A.flux z (r • v) = r • A.flux z v
  energy : ∀ z, A.flux z z = ‖z‖ ^ (A.p.toReal - 1) * ‖z‖
  holder : ∀ z v, |A.flux z v| ≤ ‖z‖ ^ (A.p.toReal - 1) * ‖v‖

end Region

/-- Joint continuity for the weak PDE with Clarkson uniform convexity
and the fixed-domain analytic estimates above as explicit inputs. -/
def Claim : Prop := ∀ (A : Region) [UniformConvexSpace A.Grad] (_ : A.Estimates)
    (f : A.Load) (g u : A.State) (fn : ℕ → A.Load) (gn un : ℕ → A.State),
    A.Weak f g u → (∀ n, A.Weak (fn n) (gn n) (un n)) →
    Tendsto fn atTop (𝓝 f) → Tendsto gn atTop (𝓝 g) → Tendsto un atTop (𝓝 u)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_332041
