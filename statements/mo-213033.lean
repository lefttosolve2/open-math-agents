import Mathlib

/-!
# An elliptic curve trivial over any extension unramified outside 7 and infinity?

Source: https://mathoverflow.net/questions/213033
Credit: @SirMacke

"Is there an elliptic curve `E/ℚ` such that `E(K)` is trivial for every finite extension `K/ℚ`
with discriminant a power of `7`?"

Conventions:
* an elliptic curve over `ℚ` is a Weierstrass curve with nonzero discriminant (`IsElliptic`);
* finite extensions `K/ℚ` are number fields, and `E(K)` is the group of `K`-points of the base
  change of `E` to `K` (the point at infinity is `0`);
* "discriminant a power of `7`" is read up to sign, `|disc K| = 7 ^ k` for some `k ≥ 0`
  (so `K = ℚ` and fields like `ℚ(√-7)` are included), matching the title "unramified outside
  7 and infinity".
-/

namespace OMA.S_mo_213033

theorem main :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∀ (K : Type) [Field K] [NumberField K],
        (∃ k : ℕ, (NumberField.discr K).natAbs = 7 ^ k) →
          ∀ P : (E.baseChange K).toAffine.Point, P = 0 := by
  sorry

end OMA.S_mo_213033
