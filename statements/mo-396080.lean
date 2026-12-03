import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Truncation on $H^\infty(\mathbb D)$ vs $H^\infty(\mathbb D^2)$

Source: https://mathoverflow.net/questions/396080

The functions in each closed unit ball are holomorphic on the open unit disc or bidisc
and have pointwise norm at most one there. Taylor coefficients are the iterated derivatives
at zero divided by the corresponding factorials. Both operator norms take the supremum of
the truncated function's norm over the entire input unit ball and open output domain.
The supremum uses the extended nonnegative reals, which also represent the finite norms
of these operators. Since both weights are at least one, every retained index is at most
`⌊x⌋₊` in each coordinate. The filter retains terms on the boundary of the triangle.
-/

namespace OMA.S_mo_396080

open scoped BigOperators ENNReal

abbrev disc : Set ℂ := Metric.ball 0 1
abbrev bidisc : Set (ℂ × ℂ) := disc ×ˢ disc

def UnitBall₁ (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f disc ∧ ∀ z ∈ disc, ‖f z‖ ≤ 1

def UnitBall₂ (f : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f bidisc ∧ ∀ z ∈ bidisc, ‖f z‖ ≤ 1

noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

noncomputable def coeff₂ (f : ℂ × ℂ → ℂ) (n m : ℕ) : ℂ :=
  coeff (fun z => coeff (fun w => f (z, w)) m) n

noncomputable def trunc₁ (x : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), coeff f n * z ^ n

noncomputable def trunc₂ (a b x : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := by
  classical
  exact ∑ nm ∈ ((Finset.range (⌊x⌋₊ + 1)) ×ˢ (Finset.range (⌊x⌋₊ + 1))).filter
    (fun nm => a * nm.1 + b * nm.2 ≤ x), coeff₂ f nm.1 nm.2 * z.1 ^ nm.1 * z.2 ^ nm.2

noncomputable def norm₁ (x : ℝ) : ℝ≥0∞ :=
  sSup {r | ∃ f, UnitBall₁ f ∧ ∃ z ∈ disc, r = ‖trunc₁ x f z‖ₑ}

noncomputable def norm₂ (a b x : ℝ) : ℝ≥0∞ :=
  sSup {r | ∃ f, UnitBall₂ f ∧ ∃ z ∈ bidisc, r = ‖trunc₂ a b x f z‖ₑ}

theorem main : ∃ a b x : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 0 < x ∧ norm₁ x < norm₂ a b x := by sorry

end OMA.S_mo_396080
