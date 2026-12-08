import Mathlib

/-!
# An elliptic curve trivial over any extension unramified outside 7 and infinity?

Source: https://mathoverflow.net/questions/213033
Credit: @minimumnz

The question, verbatim: Is there an elliptic curve `E/ℚ` such that `E(K)` is trivial for every
finite extension `K/ℚ` with discriminant a power of `7`?

Translation. An elliptic curve over `ℚ` is a Weierstrass curve `E : WeierstrassCurve ℚ` with
`E.IsElliptic`. A finite extension `K/ℚ` is a number field `K`; it is a `ℚ`-algebra through its
characteristic zero, and `E.baseChange K` is `E` over `K`. `E(K)` is the group of `K`-points of
the base change, including the point at infinity `0`, and trivial means every point is `0`.
Its discriminant is a power of `7` means `|disc K| = 7 ^ k` for some natural `k` (the
discriminant of a number field can be negative, and `k = 0` gives `K = ℚ`, whose discriminant is
`1`; the title phrases the condition as unramified outside `7` and infinity, which includes `ℚ`).
Number fields are quantified in `Type`; every number field is isomorphic to one in `Type`.

The question asks whether such a curve exists; the statement asserts that it does, so a proof
answers yes and a disproof answers no.
-/

namespace OMA.S_mo_213033

/-- There is an elliptic curve `E/ℚ` whose group of `K`-points is trivial for every number field
`K` whose discriminant is, up to sign, a power of `7`. -/
theorem main :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∀ (K : Type) [Field K] [NumberField K], (∃ k : ℕ, |NumberField.discr K| = 7 ^ k) →
        ∀ P : (E.baseChange K).toAffine.Point, P = 0 := by
  sorry

end OMA.S_mo_213033
