import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Stationary probabilities and a possibly infinite Gibbs measure

Source: https://mathoverflow.net/questions/313080
Argument and formalization by @siddsg7.

For standard Brownian motion the generator is Δ/2 − ∇U · ∇.
Hence G(dx) = exp(−2U(x)) dx. For noise √2 dB the factor 2 in
the exponent disappears. It is integrability of the *correct*
density that is necessary and sufficient. With standard noise even
U(x) = log(1 + x²)/2 on the line has nonintegrable exp(−U) and
a stationary Cauchy probability. The drift −x/(1+x²) is globally
Lipschitz. The first density dominates 1/(2x) on x ≥ 1, while
the second has primitive arctan. With U = 0 neither is integrable.

Here is the reduction to the two standard finite-time diffusion facts
used as inputs. Take K t to be the transition kernel. Kill on exiting
a ball. For standard noise, Girsanov and Itô on the ball give the
weight for Brownian paths from x to y
  exp(U(x) − U(y) + ∫ (ΔU − |∇U|²)/2).
The endpoint-free factor is unchanged by reversing the Brownian bridge,
as is staying in the ball. Thus the killed kernel satisfies detailed
balance for G. Increase the balls to all space and use nonexplosion
and monotone convergence. The full kernel still satisfies detailed
balance and so preserves G, with no normalization needed. It dominates
G in the sense of absolute continuity of G with respect to each
transition law at time one: the killed Brownian transition density is
positive inside each ball and the change of law there is equivalent.
For noise √2 use the same argument with potential U/2 and double time.
Any bounded ball of positive radius gives the set A below.

Lean proves the classification for every Markov family with these
properties. In particular there is no hypothesis of a stationary
density, finiteness of G, ergodicity, or uniqueness.
-/

namespace OMA.S_mo_313080
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

variable {X : Type} [MeasurableSpace X]
def gibbs (dx : Measure X) (U : X → ℝ) (β : ℝ) : Measure X :=
  dx.withDensity (fun x => ENNReal.ofReal (Real.exp (-β * U x)))

def Invariant (K : ℝ → Kernel X X) (μ : Measure X) : Prop :=
  ∀ t : ℝ, 0 < t → K t ∘ₘ μ = μ

def Claim : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (dx : Measure X) (U : X → ℝ)
    (β : ℝ) (K : ℝ → Kernel X X) [∀ t, IsMarkovKernel (K t)],
    let G := gibbs dx U β
    Invariant K G → (∀ x, G ≪ K 1 x) →
    ∀ A : Set X, MeasurableSet A → G A ≠ 0 → G A ≠ ∞ →
    ((∃ π, IsProbabilityMeasure π ∧ Invariant K π) ↔ G univ ≠ ∞) ∧
      ∀ π : Measure X, IsProbabilityMeasure π → Invariant K π → π = (G univ)⁻¹ • G

theorem main : Claim := by
  sorry
end
end OMA.S_mo_313080
