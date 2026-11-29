import FormalConjectures.OEIS.«179537»

/-!
# OeisA179537.conjecture2: split off the finite range

H1 is the conjecture for primes p ≤ 40, a finite computation. H2 is the open part, p > 40.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA179537_conjecture2_R1

/-- The finite range p ≤ 40. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 40 → ∀ [Fact p.Prime], p ≠ 7 →
    (letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) →
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * OeisA179537.a k) ≡ 0 [ZMOD (p : ℤ) ^ 2]

/-- The open part: p > 40. -/
def H2 : Prop :=
  ∀ p : ℕ, 40 < p → ∀ [Fact p.Prime], p ≠ 7 →
    (letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) →
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * OeisA179537.a k) ≡ 0 [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → type_of% @OeisA179537.conjecture2 := by
  intro h1 h2 p _ hm hl
  rcases Nat.lt_or_ge 40 p with hN | hN
  · exact h2 p hN hm hl
  · exact h1 p hN hm hl

end OMA.R_OeisA179537_conjecture2_R1
