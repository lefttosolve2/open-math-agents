import Mathlib

/-!
# An improper real integral for the Le Roy function

The original question asks for an integral expression for the series with
coefficient 1/(n!)^α for noninteger real α>1 and complex argument z.
Source: https://mathoverflow.net/questions/353251.

This is the classical Le Roy function. For z≠0 take the principal logarithm and
put g(x)=exp(x log z)/Γ(x+1)^α. The integral over x≥0 of
g(x)+({x}−1)g′(x) is an improper integral over a real variable, valid for
every real α≥1 and every complex z≠0. Here {x} is the fractional part.
This integrand involves Γ and its derivative. The case z=0 gives one.

The integrand on [n,n+1) is the derivative of (x−n−1)g(x). It therefore
reproduces exactly the first N terms when integrated from zero to N.
For arbitrary real cutoffs the endpoint error tends to zero by monotonicity
of Γ on [2,∞) and factorial domination. At each integer cutoff the
error is at most exp(|z|)|z|^N/(N!)^α, uniformly on bounded disks after
replacing |z| with the disk radius.

For independent contour representations and further literature see
R. Garrappa, S. Rogosin and F. Mainardi, On a generalized three-parameter
Wright function of Le Roy type (2017), https://arxiv.org/abs/2007.05925.
The formalization here uses real-variable Euler summation.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_353251

def coeff (α : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n / (((n.factorial : ℝ) ^ α : ℝ) : ℂ)

def value (α : ℝ) (z : ℂ) : ℂ := ∑' n, coeff α z n

def interpolate (α : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.log z) / ((Real.Gamma (x + 1) ^ α : ℝ) : ℂ)

/-- The first Euler summation kernel, with the endpoint convention on the left. -/
def kernel (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  g x + ((x - (⌊x⌋₊ : ℝ) - 1 : ℝ) : ℂ) * deriv g x

theorem main : ∀ α : ℝ, 1 ≤ α →
    value α 0 = 1 ∧ ∀ z : ℂ, Summable (coeff α z) ∧
    (z ≠ 0 → Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..T, kernel (interpolate α z) x)
      atTop (𝓝 (value α z)) ∧
      ∀ N : ℕ, IntervalIntegrable (kernel (interpolate α z)) volume 0 (N:ℝ) ∧
        (∫ x in (0:ℝ)..(N:ℝ), kernel (interpolate α z) x) = ∑ k ∈ Finset.range N, coeff α z k ∧
        ‖value α z - ∫ x in (0:ℝ)..(N:ℝ), kernel (interpolate α z) x‖ ≤
          (‖z‖ ^ N / (N.factorial:ℝ)^α) * Real.exp ‖z‖) := by
  sorry

end OMA.S_mo_353251
