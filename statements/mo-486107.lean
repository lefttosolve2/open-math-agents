import Mathlib

/-!
Source: https://mathoverflow.net/questions/486107

For a Noetherian local ring, an ideal primary to its maximal ideal, and any finite
list of other ideals, is the length of the indicated multi-ideal quotient eventually
a polynomial in the exponents? This is the Noetherian local setting of Trung and
Verma's mixed-multiplicity construction. The distinguished ideal is the zeroth
entry of J. Multiplying the product by J₀ raises just the zeroth exponent by one.
We form the quotient inside the product ideal, and use Mathlib's module length.
The threshold bounds all coordinates independently and the polynomial has rational
coefficients. There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_486107

def component {A : Type} [CommRing A] {k : ℕ} (J : Fin k → Ideal A) (u : Fin k → ℕ) : Ideal A :=
  ∏ i, J i ^ u i

abbrev Piece {A : Type} [CommRing A] {k : ℕ} (I : Ideal A) (J : Fin k → Ideal A) (u : Fin k → ℕ) :=
  (component J u) ⧸ Submodule.comap (component J u).subtype (I * component J u)

theorem main : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (n : ℕ) (J : Fin (n+1) → Ideal A),
    (J 0).radical = IsLocalRing.maximalIdeal A →
    ∃ (P : MvPolynomial (Fin (n+1)) ℚ) (B : ℕ), ∀ u : Fin (n+1) → ℕ,
      (∀ i, B ≤ u i) →
      ∃ m : ℕ, Module.length A (Piece (J 0) J u) = m ∧
        MvPolynomial.eval (fun i => (u i : ℚ)) P = m := by
  sorry

end OMA.S_mo_486107

