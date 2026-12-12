import OMAReductions.R_oeis_a347770_R1_H1_R1

-- Reduction oeis-a347770.R1.H1.R1.H2.R1 of step oeis-a347770.R1.H1.R1.H2
-- Credit: @survexman

/-!
Split by the exponent `4t+1` of two in the even member `s m = 2^(4t+1) r²`.

* `H1` (`t ≥ 1`): impossible. The Mersenne number `2^(2t+1) - 1 ≡ 3 (mod 4)` divides
  `2^(4t+2) - 1 = σ(2^(4t+1))`, hence divides `σ(s m) = m + s m = x² + 2Y²` with
  `Y = 2^(2t) r` and `gcd(x, Y) = 1`. Take a prime `p ≡ 3 (mod 4)` dividing it.
  Modulo `p`, `2^(2t+1) = 1` makes `2 = (2^(t+1))²` a square, so `x² + 2Y² ≡ 0`
  makes `-1` a square modulo `p`, which is a contradiction. A proof of `H1` is
  submitted together with this reduction.
* `H2` (`t = 0`): the remaining case of a coprime odd–even amicable pair
  `(x², 2r²)`, i.e. `σ(x²) = σ(2r²) = x² + 2r²` with `x, r` odd.
-/

namespace OMA.R_oeis_a347770_R1_H1_R1_H2_R1
open OMA.S_oeis_a347770

/-- The exponent of two on the even side is at least five. -/
def H1 : Prop :=
  ∀ m t r : ℕ, 1 ≤ t → Odd m → IsSquare m → Odd r → m.Coprime (s m) →
    s m = 2 ^ (4*t+1) * r^2 → s (s m) ≠ m

/-- The even side is exactly twice an odd square. -/
def H2 : Prop :=
  ∀ m r : ℕ, Odd m → IsSquare m → Odd r → m.Coprime (s m) →
    s m = 2 * r^2 → s (s m) ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a347770_R1_H1_R1.H2 := by
  intro large small m t r hm hs hr hc hform
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact small m r hm hs hr hc (by simpa using hform)
  · exact large m t r ht hm hs hr hc hform

end OMA.R_oeis_a347770_R1_H1_R1_H2_R1
