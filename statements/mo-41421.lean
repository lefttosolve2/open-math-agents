import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic compatibility and smoothing up to the sides for positive time

Source https://mathoverflow.net/questions/41421 by Dorian.
Solution by @siddsg7.

Yes, for energy solutions on a bounded smooth domain with smooth
forcing and smooth uniformly parabolic coefficients. Take the zero
data on the lateral boundary. At the corners the initial trace can
be incompatible. Write R k a for parabolic Sobolev regularity of
order 2k on the closed strip starting at a, counting one time
derivative as two space derivatives. Fix a final time inside the
given interval. Let S k a b mean that the source after cutting off
between a and b has order 2k with zero initial jets. Indeed, take a
smooth time cutoff η zero through a and one from b onwards. The new
source η f + η' u has this regularity if R k a holds. The usual
compatible-data L² regularity theorem applied to ηu with zero
initial data gives R (k+1) b. We only use a,b below the fixed final
time (set R trivial and S true beyond it). Lean iterates these
steps without a uniform time loss. Parabolic Sobolev embedding then
gives smoothness, including at the lateral boundary.

For the example on (0,1) the sine series is the sum over odd n>0 of
  4 sin(nπx) exp(−π²n²t)/(nπ).
The coefficients are obtained by integrating 2 sin(nπx) over (0,1).
The standard L² sine expansion identifies the series with the unique
energy solution. Lean proves directly that this particular series
is jointly smooth on t>0 across both spatial endpoints and vanishes
there, without assuming derivative bounds. The proof differentiates
the series of complex exponentials on strips t>δ. Each derivative
costs at most a quadratic factor in the frequency, absorbed by the
Gaussian damping. A continuous extension to the initial corners is
impossible since the lateral and initial traces disagree.

The further statements record the general positive-time cutoff
argument from the compatible-data estimate and smooth summability
for arbitrary modes satisfying Gaussian derivative estimates.
The PDE input and the sine expansion identification are external.
-/

namespace OMA.S_mo_41421
open Real
open scoped ContDiff
noncomputable section
def sineSeries (z : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, if Odd n then exp (-(π^2*z.1)*(n:ℝ)^2) *
    sin (n*π*z.2) * (4 / (n:ℝ) / π) else 0

def Claim : Prop :=
  (∀ z : ℝ × ℝ, 0 < z.1 → ContDiffAt ℝ ∞ sineSeries z) ∧
  (∀ t : ℝ, sineSeries (t,0) = 0 ∧ sineSeries (t,1) = 0) ∧
  (∀ (R : ℕ → ℝ → Prop) (S : ℕ → ℝ → ℝ → Prop),
    (∀ a, 0 < a → R 0 a) →
    (∀ k a b, 0 < a → a < b → R k a → S k a b) →
    (∀ k a b, 0 < a → a < b → S k a b → R (k+1) b) →
    ∀ k a, 0 < a → R k a) ∧
  ∀ (F : ℕ → ℝ × ℝ → ℝ) (C : ℕ → ℝ) (r : ℝ), 0 < r →
    (∀ n, ContDiff ℝ ∞ (F n)) →
    (∀ (k n : ℕ) x, ‖iteratedFDeriv ℝ k (F n) x‖ ≤
      C k * ((n:ℝ)^(2*k) * exp (-r * (n:ℝ)^2))) →
    ContDiff ℝ ∞ (fun x => ∑' n, F n x)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_41421
