import Mathlib

/-!
# Serre traces of principal parts on a Weierstrass curve

Source: https://mathoverflow.net/questions/441377 (marco)
Credit: @asternberg

Use the residue convention for the connecting map at infinity.
Set t = −x/y and w = −1/y. In the formal chart w satisfies the fixed
point equation below and t²x is numerator W w. The invariant
differential is v dt, where v is the reciprocal of the w-derivative
of the implicit equation. No division by 2 or 3 is needed.

For a principal part f/t^(n+1), its pairing with the differential
is the coefficient tracePart v n f. The principal parts of order ≤2
modulo regular terms and multiples of x compute H¹(𝒪). The kernel
criterion below identifies this quotient with the base ring.
The examples 1, y/x and x have values 0, −1 and 0. The last question
about tr ⊗ tr is not a pairing on single principal parts. Two product
lifts with the *same* diagonal x principal part give 0 and 1.
-/

namespace OMA.S_mo_441377
open PowerSeries
noncomputable section

variable {R : Type} [CommRing R]

def numerator (W : WeierstrassCurve R) (w : R⟦X⟧) : R⟦X⟧ :=
  1 - C W.a₁ * X - C W.a₂ * X^2 - (C W.a₃+C W.a₄*X)*w - C W.a₆*w^2

def step (W : WeierstrassCurve R) (w : R⟦X⟧) : R⟦X⟧ :=
  X^3 + (1 - numerator W w)*w

def den (W : WeierstrassCurve R) (w : R⟦X⟧) : R⟦X⟧ :=
  1 - C W.a₁ * X - C W.a₂ * X^2 - 2*(C W.a₃+C W.a₄*X)*w - 3*C W.a₆*w^2

def tracePart (v : R⟦X⟧) (n : ℕ) (f : R⟦X⟧) : R := coeff n (f*v)

theorem main : ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R),
    (∃! w : R⟦X⟧, constantCoeff w = 0 ∧ step W w = w) ∧
    ∀ w : R⟦X⟧, constantCoeff w = 0 → step W w = w →
      let N := numerator W w
      N*w = X^3 ∧ den W w * (w-X*derivative R w) =
        w * (-2+C W.a₁ * X+C W.a₃*w) ∧
      ∃ v : R⟦X⟧, den W w * v = 1 ∧ constantCoeff v = 1 ∧ coeff 1 v = W.a₁ ∧
        (∀ n f, tracePart v (n+1) (X*f) = tracePart v n f) ∧
        (∀ f : R⟦X⟧, tracePart v 1 f = coeff 1 f + W.a₁ * constantCoeff f) ∧
        (∀ f : R⟦X⟧, tracePart v 1 f = 0 ↔ ∃ a : R, X^2 ∣ f-C a*N) ∧
        tracePart v 0 X = 0 ∧ tracePart v 0 (-1) = -1 ∧ tracePart v 1 N = 0 ∧
        ∃ F G H J : R⟦X⟧, X^4 ∣ F*G-X^2*N ∧ X^4 ∣ H*J-X^2*N ∧
          tracePart v 1 F * tracePart v 1 G = 0 ∧
          tracePart v 1 H * tracePart v 1 J = 1 := by
  sorry

end
end OMA.S_mo_441377
