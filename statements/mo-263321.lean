import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal Wigner–Ville norms of Fourier residuals
Source: Rajesh Dachiraju, https://mathoverflow.net/questions/263321
Explicit family and proof by @siddsg7.

We give a sufficient condition for distinct exponents p = 2 and q = 4.
Use cycles per unit time and Lebesgue phase-space measure. In angular
frequency these correspond to the phase in the question and dt dθ/(2π).
The numerical value of a ratio of different norms depends on these units.
For example, dropping the factor 1/(2π) in the phase-space measure alone
would multiply the ratio for p = 2, q = 4 by (2π)^(1/4).

Specify a real even signal by its real even Fourier spectrum S. Suppose
S is integrable and square-integrable, with an exponential tail above b.
For cutoff w ≥ b, the analytic signal of the residual has spectrum
Z(ν) = 2 S(ν) for ν > w and zero below. In the frequency-domain definition
of the Wigner distribution one Fourier transforms the product
Z(ξ+u/2) conjugate(Z(ξ-u/2)) in u. This product is real and even.
It vanishes for ξ ≤ w and, at ξ = w+x with x > 0, outside -2x < u < 2x.
We integrate over the entire time-frequency plane and verify this support
restriction in the proof. Endpoints do not affect the integrals.

Both norms agree for every sufficiently high cutoff. The distribution
still takes both signs one frequency unit above each cutoff. Both norms
vanish in the limit. Thus equality of the ratio to one gives no positive
lower bound on the size of the residual. These conditions are sufficient
and we make no claim that they are necessary.
-/

namespace OMA.S_mo_263321
noncomputable section
open MeasureTheory Real Filter Topology

def Spectrum (S : ℝ → ℝ) : Prop :=
  Function.Even S ∧ Integrable S ∧ Integrable (fun x => (S x)^2)

def waveform (S : ℝ → ℝ) (t : ℝ) :=
  2 * ∫ ν in Set.Ioi (0:ℝ), S ν * cos (2*π*t*ν)

def partialSignal (S : ℝ → ℝ) (w t : ℝ) :=
  2 * ∫ ν in Set.Ioc (0:ℝ) w, S ν * cos (2*π*t*ν)

def analyticTail (S : ℝ → ℝ) (w ν : ℝ) := if w < ν then 2 * S ν else 0

/-- Wigner distribution at (time t, frequency w+x), using frequency
relative to the cutoff as second coordinate. -/
def wigner (S : ℝ → ℝ) (w t x : ℝ) : ℝ :=
  ∫ u : ℝ, analyticTail S w (w+x+u/2) * analyticTail S w (w+x-u/2) * cos ((2*π*t)*u)

def moment (S : ℝ → ℝ) (w : ℝ) (p : ℕ) :=
  ∫ q : ℝ × ℝ, |wigner S w q.1 q.2|^p

def normTwo (S : ℝ → ℝ) (w : ℝ) := √(moment S w 2)
def normFour (S : ℝ → ℝ) (w : ℝ) := √(√(moment S w 4))

def Claim : Prop :=
  Spectrum (fun ν => exp (-|ν|)) ∧
  (∀ t, waveform (fun ν => exp (-|ν|)) t = 2 / (1+(2*π*t)^2)) ∧
  ∀ (S : ℝ → ℝ) (a c b : ℝ), Spectrum S → 0 < a → c ≠ 0 → 0 ≤ b →
    (∀ ν ≥ b, S ν = c * exp (-a*ν)) →
    (∀ w ≥ b, (∀ t, waveform S t - partialSignal S w t =
        ∫ ν : ℝ, analyticTail S w ν * cos (2*π*t*ν)) ∧
      0 < wigner S w (1/8) 1 ∧ wigner S w (3/8) 1 < 0 ∧
      0 < normTwo S w ∧
      normTwo S w = 2*c^2 * exp (-2*a*w) / a ∧ normTwo S w = normFour S w) ∧
    Tendsto (fun w => normTwo S w / normFour S w) atTop (𝓝 1) ∧
    Tendsto (normTwo S) atTop (𝓝 0)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_263321
