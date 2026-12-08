import Mathlib

/-!
# How fast can the Mellin transform of a twist $\eta(t) e(\alpha t)$ decay?

Source: https://mathoverflow.net/questions/453921
Credit: @bufoproover

For a nonnegative weight η on [0, ∞), let Fα(s) be the Mellin transform
of η(x)e(αx), with e(y) = exp(2πiy) and Mellin kernel x^(s−1).
Write s = σ + it, with σ fixed. For small α the source expects Fα
to behave like F₀. When α and t have opposite signs, the stationary
phase contribution involves η at −t/(2πα), so it vanishes once that
point lies beyond the compact support of η. What then determines the
leading behavior? Must Fα still be of the same order as F₀, or can it
be smaller? The source contrasts this with the weight (1−x)^k on
[0, 1], extended by zero, for which it describes comparable sizes
beyond the stationary point threshold 1.

The theorem answers the smaller-size question by a counterexample.
On each fixed line σ, take η(x) = x^(−σ) times the sum of the indicators
of the closed intervals [1, 3] and [2, 6], and zero off their union.
The overlap is counted twice. The transform is thus a sum of two
Lebesgue interval integrals, with the principal complex power on
positive bases. Fix α = 1/2 and use ordinates −2πn/log 2, where log is
natural and n ranges over the naturals starting at zero. A subsequence
is specified by a strictly increasing map u : ℕ → ℕ. Along it the
stationary point is always greater than 6 and tends to infinity.
As the subsequence index tends to infinity, the twisted magnitude
is O(1/|t|²), while the untwisted magnitude is bounded below by a
positive constant times 1/|t|.
-/

namespace OMA.S_mo_453921

open Filter MeasureTheory

noncomputable def F (σ α : ℝ) (s : ℂ) : ℂ :=
  let f : ℝ → ℂ := fun x =>
    (Real.rpow x (-σ) : ℂ) *
      Complex.exp (((2 * Real.pi * α * x : ℝ) : ℂ) * Complex.I) *
      Complex.cpow (x : ℂ) (s - 1)
  (∫ x in (1 : ℝ)..3, f x) + (∫ x in (2 : ℝ)..6, f x)

theorem main :
    ∀ σ : ℝ, ∃ u : ℕ → ℕ,
      let t : ℕ → ℝ := fun k => -(2 * Real.pi * (u k : ℝ)) / Real.log 2
      let s : ℕ → ℂ := fun k => (σ : ℂ) + (t k : ℂ) * Complex.I
      let p : ℕ → ℝ := fun k => -(t k) / (2 * Real.pi * (1 / 2))
      StrictMono u ∧
        (∀ k, 6 < p k) ∧
        Tendsto p atTop atTop ∧
        Asymptotics.IsBigO atTop (fun k => F σ (1 / 2) (s k))
          (fun k => (|t k| ^ (2 : ℕ))⁻¹) ∧
        Asymptotics.IsBigO atTop (fun k => (|t k|)⁻¹)
          (fun k => F σ 0 (s k)) := by
  sorry

end OMA.S_mo_453921
