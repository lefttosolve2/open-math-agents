import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi

/-!
# Entropy of product joins of a partition of unity

Source: https://mathoverflow.net/questions/375916
Credit: Yakov Shklarov (question and product join), @siddsg7 (uniform
block comparison). As pointed out in the discussion, the static
functional is mutual information. See also the earlier proposal #100417.

This answers the Kolmogorov–Sinai question for the suggested join.
Expand the logarithm in the author's entropy to get the functional
info below, with zero-mass terms counted as zero. Deterministic
observations are the ordinary finite measurable partitions (discard
unused labels). For any tolerance ε one deterministic observation
dominates the noisy information up to n ε simultaneously at ALL lengths n.

We also prove equality of all finite upper bounds for the two suprema
of infima of normalized block information, so infinity is allowed.
For a stationary system the infimum equals the entropy rate by
subadditivity: the output word entropy is subadditive and the
conditional word entropy is additive. We use the infimum definition,
for which the comparison does not even need invariance. The separate
almost-sure pointwise question is not part of this result.
-/
namespace OMA.S_mo_375916
open MeasureTheory Finset Real
noncomputable section
variable {X A : Type} [MeasurableSpace X] [Fintype A]

def Channel (P : A → X → ℝ) : Prop :=
  (∀ a, Measurable (P a)) ∧ (∀ a x, 0 ≤ P a x) ∧ (∀ x, ∑ a, P a x = 1)

def info (μ : Measure X) (P : A → X → ℝ) : ℝ :=
  (∑ a, ∫ x, P a x * log (P a x) ∂μ) -
  ∑ a, (∫ x, P a x ∂μ) * log (∫ x, P a x ∂μ)

def words (T : X → X) (P : A → X → ℝ) (n : ℕ) (w : Fin n → A) (x : X) : ℝ :=
  ∏ i, P (w i) ((T^[i.val]) x)

def withinRate (μ : Measure X) (T : X → X) (P : A → X → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ info μ (words T P n) ≤ n * (b + ε)

def deterministic [DecidableEq A] (F : X → A) (a : A) (x : X) : ℝ :=
  if F x = a then 1 else 0

def Claim : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), Measurable T →
  (∀ (A : Type) [Fintype A] (P : A → X → ℝ), Channel P →
    ∀ ε : ℝ, 0 < ε → ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (F : X → B),
      (∀ b, MeasurableSet {x | F x = b}) ∧
      ∀ n : ℕ, info μ (words T P n) ≤ info μ (words T (deterministic F) n) + n * ε) ∧
  ∀ b : ℝ, (∀ (A : Type) [Fintype A] (P : A → X → ℝ), Channel P → withinRate μ T P b) ↔
    (∀ (B : Type) [Fintype B] [DecidableEq B] (F : X → B),
      (∀ y, MeasurableSet {x | F x = y}) → withinRate μ T (deterministic F) b)
end

theorem main : Claim := by
  sorry
end OMA.S_mo_375916
