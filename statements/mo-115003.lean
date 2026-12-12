import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A finite regional test for geometric convergence of Metropolis–Hastings

Source: https://mathoverflow.net/questions/115003
Credit: @siddsg7. Background: Doeblin minorization and Tierney,
Markov Chains for Exploring Posterior Distributions (1994).

On the support of the target π write the proposal with respect to π:
if the ordinary target density is p and proposal density is g(x,y),
use q(x,y) = g(x,y)/p(y). The accepted density with respect to π is
then min(q(x,y),q(y,x)). K is the stationary MH kernel. Only domination
of its accepted integral is needed, since rejection adds positive mass.

Partition the state space into finitely many regions, for example by
mode. Supply lower bounds w(i,j) on BOTH density ratios on each
rectangle. Zeros are permitted. Pick a hub and routes to it of equal
length (loops may pad). Multiply each step's weight by the mass of
its destination region. If the smallest product is at least ε > 0,
then after k whole blocks the uniform event error is at most (1-ε)^k.
The table below stores the next step by number of steps remaining.
For a practical test maximize the product by dynamic programming.
Certified lower bounds on the region masses suffice by monotonicity.

For instance, three regions of mass 1/3 can propose a target-conditional
draw in either neighboring region with probability 1/3 each and use
the balance locally. With the middle region as hub each proposal has
a common 1/3 component. Longer chains use multiple steps. This is a
sufficient test. It can fail even for a geometrically ergodic sampler.
Finite trajectory diagnostics cannot supply the required global bounds.
-/
namespace OMA.S_mo_115003
open MeasureTheory ProbabilityTheory
noncomputable section
variable {X : Type} [MeasurableSpace X] {m : ℕ}

def Test (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Set.Icc 0 1
def T (K : Kernel X X) (f : X → ℝ) (x : X) : ℝ := ∫ y, f y ∂K x
def acc (q : X → X → ℝ) (x y : X) := min (q x y) (q y x)

def routes (mass : Fin m → ℝ) (w : Fin m → Fin m → ℝ) (hub : Fin m)
    (via : ℕ → Fin m → Fin m) : ℕ → Fin m → ℝ
  | 0, i => w i hub
  | n+1, i => w i (via n i) * mass (via n i) * routes mass w hub via n (via n i)

def Claim : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X X) [IsMarkovKernel K] (q : X → X → ℝ),
    (∀ x y, 0 ≤ q x y) → (∀ x, Integrable (acc q x) π) →
    (∀ f, Test f → (∫ x, T K f x ∂π) = ∫ x, f x ∂π) →
    (∀ f, Test f → ∀ x, (∫ y, acc q x y * f y ∂π) ≤ T K f x) →
    ∀ (m : ℕ) (mode : X → Fin m) (w : Fin m → Fin m → ℝ),
    (∀ i, MeasurableSet {x | mode x = i}) → (∀ i j, 0 ≤ w i j) →
    (∀ x y, w (mode x) (mode y) ≤ q x y ∧ w (mode x) (mode y) ≤ q y x) →
    ∀ (hub : Fin m) (via : ℕ → Fin m → Fin m) (d : ℕ) (ε : ℝ),
    let mass := fun i => π.real {x | mode x = i}
    0 < ε → ε ≤ 1 →
    (∀ i, ε ≤ routes mass w hub via d i * mass hub) →
    ∀ (k r : ℕ) (E : Set X), MeasurableSet E → ∀ x,
      |(T K)^[k*(d+1)+r] (E.indicator (fun _ => 1)) x - π.real E| ≤ (1-ε)^k
end
theorem main : Claim := by
  sorry
end OMA.S_mo_115003
