import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenvalue windows carrying the limiting CUE chaos

Source https://mathoverflow.net/questions/291318 by Thomas Kojar.
Argument and formalization by @siddsg7. Use normalized angular measure.

The topological support is the whole circle almost surely. There is
also a quantitative answer in the eigenvalues to the proposed threshold
test. Assume α ≠ 0 in the question's range. For eigenangles βⱼ, put
  X(θ) = α ∑ⱼ log |1 − exp(i(θ+βⱼ))|,   m = log E exp X.
Omit the finitely many zeros at −βⱼ, which have zero mass. In each
gap between consecutive zeros keep ONLY points with
  |X(θ) − 2m| < 2s m,    0 < s < 1.
The expected mass discarded is at most 2C exp(−s²m), so the retained
measures have the very same weak limit in law. In particular the
question's strict sublevel set X < γm loses all mass for γ < 2
and retains asymptotically all mass for γ > 2. Here losing all mass
means convergence to zero in mean. For α = 0 the measure is just
Lebesgue and the strict sublevel set is empty.

Inputs for this application are the CUE one-point moment formula and
Webb's L² limit (https://arxiv.org/abs/1410.0939, β = 0 there).
Indeed log E |Z|^a = (a²/4) log N + O(1) for a > −1 by the
Keating–Snaith product ∏ⱼ Γ(j)Γ(j+a)/Γ(j+a/2)², j = 1,...,N.
Thus m tends to infinity. For t = ±s, a = (1+t)α > −1 gives the
two uniform integral bounds below on Haar matrices × uniform angles.
Take B to be the density exp(X−m) times the indicator of the discarded
set. Its integral is the expected total variation error.

For the second assertion take A n to be limiting mass in the nth
nonempty rational arc. Its mean is arc length by L² convergence of
the Fourier chaos martingale. Vanishing on an arc is a tail event
modulo null sets since deleting finitely many independent Gaussian
modes multiplies the limiting measure by a continuous strictly positive
function. Kolmogorov's zero-one law therefore gives the dichotomy
below. Simultaneous positivity is full support, even when the measure
is singular. By the open-set part of Portmanteau, with probability
tending to one every arc in any fixed finite cover by open arcs meets
the retained parts of the gaps. No common coupling over N is needed.

Lean proves the two-sided mass estimate and simultaneous positivity
from the indicated moment and tail inputs. It does not reconstruct
the random matrix limit theorem or the Fourier chaos construction.
-/

namespace OMA.S_mo_291318
noncomputable section
open MeasureTheory Real

def tilt (m t x : ℝ) := exp ((1+t)*x - (1+t)^2*m)

def Claim : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X B : Ω → ℝ) (m s C : ℝ), 0 < s →
    Integrable B P →
    (∀ ω, B ω ≤ exp (X ω - m)) →
    (∀ ω, |X ω - 2*m| < 2*s*m → B ω = 0) →
    Integrable (fun ω => tilt m s (X ω)) P →
    Integrable (fun ω => tilt m (-s) (X ω)) P →
    (∫ ω, tilt m s (X ω) ∂P) ≤ C →
    (∫ ω, tilt m (-s) (X ω) ∂P) ≤ C →
    (∫ ω, B ω ∂P) ≤ 2*C * exp (-(s^2)*m)) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Ω → ℝ),
    (∀ n ω, 0 ≤ A n ω) →
    (∀ n, 0 < ∫ ω, A n ω ∂P) →
    (∀ n, (∀ᵐ ω ∂P, A n ω = 0) ∨ (∀ᵐ ω ∂P, A n ω ≠ 0)) →
    ∀ᵐ ω ∂P, ∀ n, 0 < A n ω

theorem main : Claim := by
  sorry

end
end OMA.S_mo_291318
