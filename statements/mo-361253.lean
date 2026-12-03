import Mathlib

/-!
# MO 361253: primes of multiplicative reduction for elliptic curves with rational ℓ-torsion

Source: https://mathoverflow.net/questions/361253
Credit: @mjkang-estrella

The question. Fix `ℓ ∈ {5, 7}` and let `E` be an elliptic curve over `ℚ` with a rational point of
order `ℓ`. Let `p ≠ ℓ` be a prime at which `E` has multiplicative reduction, and suppose that `p`
occurs in the prime factorization of the denominator of `j(E)` with an exponent not divisible by
`ℓ`. Is it true that `p ≡ ±1 (mod ℓ)`? The asker observed this on LMFDB data and asked for a proof.

Translation choices.
* `E` is a `WeierstrassCurve ℚ` with `E.IsElliptic` (nonzero discriminant); every elliptic curve
  over `ℚ` has such a model, and `j(E)` is `E.j`.
* A rational `ℓ`-torsion generator is a point `P` of the group `E(ℚ)` (Mathlib's
  `E.toAffine.Point`, the affine nonsingular points together with the point at infinity) with
  `addOrderOf P = ℓ`.
* Multiplicative reduction at `p` is Mathlib's `HasMultiplicativeReduction` for a minimal
  Weierstrass model of `E` over `ℤ_[p]` (after base change of `E` to `ℚ_[p]`): the discriminant of
  the minimal model has positive `p`-adic valuation and its `c₄` is a `p`-adic unit.
* The exponent of `p` in the denominator of `j(E)` is `(E.j).den.factorization p`, where `den` is
  the positive denominator of the rational number in lowest terms. The hypothesis that this
  exponent is not divisible by `ℓ` already forces it to be positive, so `p` does occur.
* `p ≡ ±1 (mod ℓ)` is written `p % ℓ = 1 ∨ p % ℓ = ℓ - 1`.
* `main` states the positive answer.

Already answered on MathOverflow: yes, by the asker and by a second answer (via Néron models and
component groups); the proof here instead goes through the Tate normal form.
-/

namespace OMA.S_mo_361253

/-- `E` has multiplicative reduction at the prime `p`: a minimal Weierstrass model of `E` over
`ℤ_[p]` (of the base change of `E` to `ℚ_[p]`) has multiplicative reduction. -/
def HasMultRedAt (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p]

/-- For `ℓ ∈ {5, 7}`, an elliptic curve over `ℚ` with a rational point of order `ℓ`, and a prime
`p ≠ ℓ` of multiplicative reduction whose exponent in the denominator of `j(E)` is not divisible
by `ℓ`, we have `p ≡ ±1 (mod ℓ)`. -/
theorem main : ∀ ℓ ∈ ({5, 7} : Finset ℕ), ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point), addOrderOf P = ℓ →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → HasMultRedAt E p →
    ¬ ℓ ∣ (E.j).den.factorization p →
    p % ℓ = 1 ∨ p % ℓ = ℓ - 1 := by
  sorry

end OMA.S_mo_361253
