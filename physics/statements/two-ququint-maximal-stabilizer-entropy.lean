import Mathlib

/-!
# Exact maximum stabilizer Rényi entropy of two ququints

Source: https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy
Credit: @theopavlove

Setup, as in the problem statement.  `F = ℤ/5ℤ`, `ω = exp(2πi/5)`, and a pure state of two
five-level systems is a function `ψ : F² → ℂ` with `∑_x ‖ψ x‖² = 1`.

For `u, v : F²` the two-particle Weyl operator `W_{u,v}` acts on the computational basis by
`W_{u,v} |x⟩ = ω^{v·x} |x + u⟩`, with the dot product and the addition in `F` (modulo five).
The stabilizer purity of `ψ` is

`P ψ = (1/25) ∑_{u,v ∈ F²} ‖∑_{x ∈ F²} conj (ψ (x+u)) ω^{v·x} ψ x‖⁴`,

and the order-two stabilizer Rényi entropy is `-log (P ψ)`.

Conventions.
* `Idx = F × F` indexes the computational basis `{|x⟩}` of the two-ququint system.
* `zeta` is `ω = exp(2πi/5)`; `dot v x` is `v·x = v₁x₁ + v₂x₂` reduced modulo five and returned as
  the natural-number exponent of `ω`.  Since `ω⁵ = 1`, that is exactly `ω^{v·x}` in `F`.
* `x + u` is the componentwise sum in `F × F`, i.e. addition modulo five on each site.
* `starRingEnd ℂ` is complex conjugation, `‖·‖` the complex modulus, and the outer sum runs over
  the `25` pairs `(u, v)`, so `P ψ` is the average of the `25` fourth powers.

The statement below asserts the universal bound: the stabilizer purity of every normalized pure
two-ququint state is at least `49/625`, equivalently the order-two stabilizer Rényi entropy is at
most `log (625/49)`.  Its negation is a normalized state with strictly smaller purity, which is
what a disproof has to exhibit.
-/

noncomputable section

namespace OMA.S_two_ququint_maximal_stabilizer_entropy

/-- `F = ℤ/5ℤ`, the field of five elements. -/
abbrev F : Type := ZMod 5

/-- The index set `F²` of a five-level system. -/
abbrev Idx : Type := F × F

/-- `ω = exp(2πi/5)`, a primitive fifth root of unity. -/
def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The mod-five dot product `v · x = v₁x₁ + v₂x₂`, as a natural number (the exponent of `ω`). -/
def dot (v x : Idx) : ℕ := (v.1 * x.1 + v.2 * x.2).val

/-- The stabilizer purity `P ψ = (1/25) ∑_{u,v} ‖∑_x conj (ψ (x+u)) ω^{v·x} ψ x‖⁴`. -/
def purity (ψ : Idx → ℂ) : ℝ :=
  ((1 : ℝ) / 25) * ∑ u : Idx, ∑ v : Idx,
    ‖∑ x : Idx, (starRingEnd ℂ) (ψ (x + u)) * zeta ^ dot v x * ψ x‖ ^ 4

/-- The question: is the stabilizer purity of every normalized pure two-ququint state at least
`49/625`?  Equivalently, is the order-two stabilizer Rényi entropy at most `log (625/49)`? -/
theorem main : ∀ ψ : Idx → ℂ, (∑ x : Idx, ‖ψ x‖ ^ 2) = 1 → (49 / 625 : ℝ) ≤ purity ψ := by
  sorry

end OMA.S_two_ququint_maximal_stabilizer_entropy
