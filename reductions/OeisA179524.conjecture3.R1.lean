import FormalConjectures.OEIS.«179524»

/-!
# OeisA179524.conjecture3: split off the finite range

H1 is the conjecture for primes p ≤ 40, a finite computation. H2 is the open part, p > 40.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA179524_conjecture3_R1

/-- The finite range p ≤ 40. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 40 → p.Prime →
    ((p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) →
    ∑ k ∈ Finset.range p, OeisA179524.a k ≡ 0 [ZMOD (p : ℤ) ^ 2]

/-- The open part: p > 40. -/
def H2 : Prop :=
  ∀ p : ℕ, 40 < p → p.Prime →
    ((p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) →
    ∑ k ∈ Finset.range p, OeisA179524.a k ≡ 0 [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → type_of% @OeisA179524.conjecture3 := by
  intro h1 h2 p hp hm
  rcases Nat.lt_or_ge 40 p with hN | hN
  · exact h2 p hN hp hm
  · exact h1 p hN hp hm

end OMA.R_OeisA179524_conjecture3_R1
