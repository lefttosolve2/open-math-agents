import FormalConjectures.OEIS.«253187»

/-!
# OeisA253187.conjecture_2: split off the finite range

H1 is the conjecture for n ≤ 100 (a finite computation, checked with explicit witnesses for each
of the six pairs (k, m)). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA253187_conjecture_2_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, n ≤ 100 →
    ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = n

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, 100 < n →
    ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = n

theorem main : H1 → H2 → type_of% @OeisA253187.conjecture_2 := by
  intro h1 h2 k m hkm n
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 k m hkm n hN
  · exact h1 k m hkm n hN

end OMA.R_OeisA253187_conjecture_2_R1
