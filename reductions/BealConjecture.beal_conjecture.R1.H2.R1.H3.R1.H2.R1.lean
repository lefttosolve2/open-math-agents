import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2
-- Credit: @Anthial
-- Apache-2.0

/-!
# Splitting the primitive quartic wall by the output exponent

Step H2 (of reduction `BealConjecture.beal_conjecture.R1.H2.R1.H3.R1`) says:
for nonzero `A, B, C` with `Nat.gcd A B = 1` and primes `p, q > 2`,
`A^4 + B^p ≠ C^q`. This is the generalized Fermat wall of signature (4, p, q)
in its primitive case. Split it by the output exponent:

* `H1` — the signature (4, p, 3) branch: `A^4 + B^p = C^3` has no primitive
  solutions for `p ≥ 17` (Fouvry–Kowalski, "Quelques applications du
  formalisme p-adique", the (4,3,p)-application: modular method via
  `X(2)`-parametrization); the small exponents `(4,3,3)`, `(4,3,4)` are
  Bruin, "The generalized Fermat equation with signatures (3, 3, 4) and
  (4, 3, 4)".
* `H2` — the branch `5 ≤ q`: signature (4, p, q) with both exponents odd
  primes `≥ 5`; solved cases: Billiard–Bruin–Mhedi–Toumani (4, 3, q),
  Darmon–Merel large-exponent families. The remaining subfamily `p, q ≥ 5`
  is frontier (no published complete solution); the notes on this step
  should record sub-splits as they are published.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime →
    Nat.gcd A B = 1 → q = 3 → A ^ 4 + B ^ p ≠ C ^ q

def H2 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime →
    Nat.gcd A B = 1 → 5 ≤ q → A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 A B C p q hA hB hC hp hpp hq hqp hc
  have hq35 : q = 3 ∨ 5 ≤ q := by
    have hq3 : 3 ≤ q := by omega
    have hodd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hqp).resolve_left
      (by intro h; omega)
    by_cases hq3' : q = 3
    · exact Or.inl hq3'
    · right
      omega
  cases hq35 with
  | inl hq3 => exact h1 hA hB hC hp hpp hq hqp hc hq3
  | inr hq5 => exact h2 hA hB hC hp hpp hq hqp hc hq5

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
