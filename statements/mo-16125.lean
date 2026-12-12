import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A multiscale data entropy that recovers the distance histogram

Source: https://mathoverflow.net/questions/16125
Credit: @siddsg7. Background: Rényi entropy of order two and the
information potential approach of Principe et al. The source discussion
also mentions correlation sums.

Choose a measurement resolution h>0. Average max(1-|xᵢ-xⱼ|/h,0)
over ALL ordered sample pairs, including the diagonal, then take minus
the natural logarithm. This is a closed form in the observations alone.
It equals the order-two differential entropy after adding independent
uniform [0,h] jitter to a uniform sample index, minus log h. Thus there
is a precise meaning to the score without fitting a population law.
It handles ties. It vanishes on a constant sample and reaches log n
for h-separated observations. For a single example, (0,0,2) at width
one gives log(9/5). Rescaling observations and resolution together or
translating all data does not change the result.

The entire curve retains the empirical pair-distance distribution.
Multiply the exponential of minus the score by h. Its right slope
is exactly the fraction of pairs within distance h. The finite
difference below is exact whenever no pair distance intervenes.
This is a statistic at a chosen scale. There is no claim that it
identifies the entropy of an unspecified source distribution.
-/
namespace OMA.S_mo_16125
open MeasureTheory
noncomputable section
variable {n : ℕ}

def box (h x : ℝ) := (Set.Icc x (x+h)).indicator (fun _ => (1:ℝ))
def density (x : Fin n → ℝ) (h t : ℝ) := (∑ i, box h (x i) t) / (n*h)
def overlap (x : Fin n → ℝ) (h : ℝ) :=
  ∑ i, ∑ j, max (h - |x i - x j|) 0
def score (x : Fin n → ℝ) (h : ℝ) := -Real.log (overlap x h / (n^2*h))

def Claim : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → ℝ) (h : ℝ), 0 < h →
    (∫ t, density x h t) = 1 ∧
    Real.exp (-score x h) = h * ∫ t, density x h t ^ 2 ∧
    0 ≤ score x h ∧ score x h ≤ Real.log n ∧
    ∀ d : ℝ, 0 < d → (∀ i j, |x i - x j| ≤ h ∨ h+d ≤ |x i - x j|) →
      ((h+d)*Real.exp (-score x (h+d)) - h*Real.exp (-score x h))/d =
        (∑ i, ∑ j, if |x i - x j| ≤ h then (1:ℝ) else 0)/n^2
end
theorem main : Claim := by
  sorry
end OMA.S_mo_16125
