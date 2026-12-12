import Mathlib

/-!
# Distribution of the computable numbers on the real number line

Source: https://mathoverflow.net/questions/81797
Credit: @0u-Y

Consider ordinary plain Kolmogorov complexity in any optimal binary
description language. An n-bit program has its length available to it.
The optimal interpreter can simulate each particular rational-output
decoder at fixed additive overhead. PlainOrder records only necessary
properties, so the result applies even to sequences that include more
positive reals. No ordering within a complexity class is prescribed.

The source asks about shrinking histograms with the height at a chosen
point held fixed. We allow arbitrary nonnegative vertical normalization,
including this choice. A limiting distribution is understood through
continuous compactly supported test functions. Thus even convergence
locally on the line to a nonzero distribution is ruled out. Escape of
some probability mass to infinity, as in the answer on MathOverflow,
would alone leave this possibility open.
-/

namespace OMA.S_mo_81797
open Filter Topology MeasureTheory
noncomputable section

/-- Necessary properties of an enumeration by increasing plain description length.
K i is the length of a chosen shortest binary program for x i and bits i is
its payload. Prefixing a sentinel one preserves leading zeros and gives a
single injective encoding of programs of all lengths. Ties may be arbitrary.
The universality condition only needs rational outputs and allows each fixed
pair of primitive recursive numerator and denominator algorithms a constant
overhead independent of both the length n and the n-bit input k. -/
def PlainOrder (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ Function.Injective x ∧
  ∃ K bits : ℕ → ℕ, Monotone K ∧
    (∀ i, bits i < 2 ^ K i) ∧ Function.Injective (fun i => 2 ^ K i + bits i) ∧
    ∀ p d : ℕ → ℕ → ℕ, Primrec₂ p → Primrec₂ d →
      ∃ C : ℕ, ∀ n k : ℕ, k < 2 ^ n → 0 < p n k → 0 < d n k →
        ∃ i, K i ≤ n + C ∧ x i = (p n k : ℝ) / (d n k : ℝ)

/-- Each observation can be spread anywhere in its shrinking bin. This includes
uniform density within a bin, or the point mass at a bin representative. -/
def ShrinkingBins (x : ℕ → ℝ) (μ : ℕ → ℕ → Measure ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ N i : ℕ, i < N → IsProbabilityMeasure (μ N i) ∧
      ∀ᵐ y ∂(μ N i), |y - x i| ≤ δ N

/-- Testing an arbitrarily rescaled histogram against a function.
The scalar can in particular normalize the height at a chosen point. -/
def histogram (μ : ℕ → ℕ → Measure ℝ) (scale : ℕ → ℝ) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  scale N * ∑ i ∈ Finset.range N, ∫ y, f y ∂(μ N i)

/-- A vague limit of vertically rescaled shrinking-bin histograms is necessarily
zero. No assumption on the treatment of ties or rate of shrinkage is needed. -/
theorem main :
    ∀ {x : ℕ → ℝ} (_hx : PlainOrder x)
    {μ : ℕ → ℕ → Measure ℝ} (_hb : ShrinkingBins x μ)
    {scale : ℕ → ℝ} (_hs : ∀ N, 0 ≤ scale N)
    {L : (ℝ → ℝ) → ℝ} (_hlim : ∀ g, Continuous g → HasCompactSupport g →
      Tendsto (histogram μ scale g) atTop (𝓝 (L g))),
    ∀ f, Continuous f → HasCompactSupport f → L f = 0 := by
  sorry

end
end OMA.S_mo_81797
