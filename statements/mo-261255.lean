import Mathlib

/-!
# Near equality in the subset-sum Fourier norm bound

The frequencies are a finite set of distinct positive integers below `N`.
Its cardinality is the floor of `(1 - δ) * log₂ N`, and each Fourier factor
is the norm of `1 + exp(2π i n α)`. Both norms use Lebesgue measure on the
unit interval. Cauchy–Schwarz bounds the `L¹` integral by the square root
of the `L²` integral of the square. With the source's `C * 2 ^ k` bound
on that squared norm, the bound to be approached is `√(C * 2 ^ k)`.

The near-equality question is expressed as existence of a single constant
`C` and arbitrarily small positive choices of `δ`. Once a `δ` is chosen it
stays fixed while the allowed relative error tends to zero and `N` can grow
arbitrarily large. This captures the near-saturation question in the regime
of density close to the binary scale.

Source question on [MathOverflow](https://mathoverflow.net/questions/261255).
-/

namespace OMA.S_mo_261255

open scoped BigOperators

noncomputable def fourierProduct (S : Finset ℕ) (α : ℝ) : ℝ :=
  ∏ j ∈ S, ‖1 + Complex.exp (((2 * Real.pi * (j : ℝ) * α : ℝ) : ℂ) * Complex.I)‖

theorem main :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ < min δ₀ (1 / 2) ∧
        ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ (N : ℕ) (S : Finset ℕ),
          max 2 N₀ ≤ N ∧ (∀ j ∈ S, 0 < j ∧ j < N) ∧
          S.card = ⌊(1 - δ) * (Real.log (N : ℝ) / Real.log 2)⌋₊ ∧
          (∫ α in (0 : ℝ)..1, fourierProduct S α ^ 2) ≤ C * 2 ^ S.card ∧
          (1 - ε) * Real.sqrt (C * 2 ^ S.card) ≤ ∫ α in (0 : ℝ)..1, fourierProduct S α := by
  sorry

end OMA.S_mo_261255
