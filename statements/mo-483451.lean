import Mathlib

/-!
# Which data force projective ramification in a hyperelliptic division field?

Source: https://mathoverflow.net/questions/483451 (Anwesh Ray)
Credit: @asternberg

The question specifies the discriminant of f, with no minimality or
local integrality hypothesis on the equation. For every positive e,
including 1, we give two genus-two models over ℚ with integral
discriminants of valuation e and opposite projective inertia tests.
The construction distinguishes this reading from integral models.

The unscaled branch locus consists of X²=m, X=1 and X²=−1. For m=ℓ^M
there is a single ordinary nonseparating node of thickness M at ℓ.
The Picard–Lefschetz inertia generator has the transvection block below
and is the identity on a complementary symplectic plane. Scaling the
ordinate by ℓ^k does not change that action. At k=0 the same result
gives the test for this integral one-node model.
-/

namespace OMA.S_mo_483451

open Polynomial

noncomputable section

def raw (m : ℚ) : ℚ[X] := (X^2 - C m) * ((X - C 1) * (X^2 + C 1))

def model (l e k : ℕ) : ℚ[X] :=
  C ((l:ℚ)^k)⁻¹ ^ 2 * raw ((l:ℚ)^(e+16*k))

def exactOrder (l e : ℕ) (x : ℚ) : Prop :=
  ∃ u : ℤ, ¬ (l:ℤ) ∣ u ∧ x = (l:ℚ)^e * (u:ℚ)

def inertia (n M : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  !![1,(M:ZMod n);0,1]

def trivialModSign (n M : ℕ) :=
  inertia n M = 1 ∨ inertia n M = -1

theorem main : ∀ l n e : ℕ, Nat.Prime l → 2 < l → Nat.Prime n → 2 < n → l ≠ n → 0 < e →
    (∀ k, (model l e k).natDegree = 5 ∧ exactOrder l e (model l e k).discr ∧
      (trivialModSign n (e+16*k) ↔ n ∣ e+16*k)) ∧
    (∃ i j, trivialModSign n (e+16*i) ∧ ¬trivialModSign n (e+16*j)) := by
  sorry

end
end OMA.S_mo_483451
