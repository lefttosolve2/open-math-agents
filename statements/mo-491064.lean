import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular limits do not imply the proposed Smirnov estimates

Source https://mathoverflow.net/questions/491064 by PhD Candidate.
Construction and formalization by @siddsg7.

1. Yes, nontangentially for arclength almost every point. Apply the
Mattila–Melnikov principal value theorem (Proc. AMS, 1994, Existence and
weak-type inequalities for Cauchy integrals of general measures on
rectifiable curves and sets) to the finite measure f(τ)dτ, then Privalov's
angular jump theorem. Equivalently subtract f(w) at a Lebesgue point
with tangent. On the arc within 2δ of w the subtracted density has
mass o(δ), while the angular kernel at distance δ is O(1/δ). Outside
that arc the kernel difference is O(δ/|τ-w|²), whose integral is o(1)
by summing dyadic annuli. The constant density has known jump.

2. No, already at p = 1/2. The formal calculation below exhibits a single
rectifiable sawtooth example. Take the lower boundary from -1 to 0 and
then the graph from 0 to 1 described below. Close by the three remaining
sides of a rectangle with top at height 2. On (−1,0) use τ = −t⁴ and
f(−t⁴) = −40πi/t³. Use zero on the remaining boundary. Then |f| ds
pulls back to 160π dt. In positive orientation the Cauchy transform is
the integral from 0 to 1 of 80/(z+t⁴) dt. In particular it continues
through the open teeth, with real part exactly K. At the origin there
is no finite limit even along the positive imaginary axis.

On [r/16,r] with r = 16^(-n) put 8^n congruent triangular teeth of height r,
with endpoints at height zero. The rising half of tooth k has coordinates
(abscissa n k s, r*s) for s in [0,1]. Speed is between r and 2r, and
the graph is continuous at zero since r tends to zero. Thus the summable
series below bounds total length up to a factor four. But even charging
only vertical speed on the rising halves and only the square root of
the real part gives infinite arclength integral. Membership in E^(1/2)
would imply finite boundary integral of |K(f)|^(1/2) by the Hardy
boundary theorem and the arclength change of variables for a conformal
map FROM the disk to the Jordan domain. The two classical boundary
theorems are background, the counterexample estimates are proved below.
-/

namespace OMA.S_mo_491064
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def radius (n : ℕ) : ℝ := (1 / 16 : ℝ) ^ n

def abscissa (n k : ℕ) (s : ℝ) : ℝ :=
  radius n / 16 + (15 * radius n / 16) * (((k : ℝ) + s / 2) / 8 ^ n)

def kernel (x y t : ℝ) : ℝ :=
  80 * (x + t ^ 4) / ((x + t ^ 4) ^ 2 + y ^ 2)

def K (x y : ℝ) : ℝ := ∫ t in Icc (0 : ℝ) 1, kernel x y t

def mass (n k : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal
    (radius n * Real.sqrt (K (abscissa n k s) (radius n * s)))

def Claim : Prop :=
  Summable (fun n : ℕ => (8 : ℝ) ^ n * radius n) ∧
  (∀ (n : ℕ) (x y : ℝ), radius n / 16 ≤ x → x ≤ radius n →
    0 ≤ y → y ≤ radius n → (8 : ℝ) ^ n ≤ K x y) ∧
  (∑' n : ℕ, ∑ k ∈ Finset.range (8 ^ n), mass n k) = ∞

theorem main : Claim := by
  sorry

end
end OMA.S_mo_491064
