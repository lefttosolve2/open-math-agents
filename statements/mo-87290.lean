import Mathlib

/-!
# Explicitly generating `1` in `Ra + Rb₁b₂`

Source: https://mathoverflow.net/questions/87290
Problem posted on MathOverflow (CC BY-SA 4.0).

Let `R` be a unital commutative ring and `a, b₁, b₂ ∈ R`. If `Ra + Rb₁ = R` and `Ra + Rb₂ = R`
then `Ra + Rb₁b₂ = R`. Given `f₁, g₁, f₂, g₂` with `f₁a + g₁b₁ = 1 = f₂a + g₂b₂`, can one
construct `f, g` with `fa + gb₁b₂ = 1` explicitly? The motivation is a noncommutative analogue
for quasi-commuting elements (`ab = λba`): does `Ra + Rb₁ = R` and `Ra + Rb₂ = R` imply
`Ra + Rb₁b₂ = R` there?

`main` gives both answers:
* in the commutative case, `f = f₁af₂ + f₁g₂b₂ + g₁b₁f₂` and `g = g₁g₂` work (a comment on the
  MathOverflow thread);
* in any ring, if `ab₂ = λb₂a` for some `λ ∈ R`, then `Ra + Rb₁ = R` and `Ra + Rb₂ = R` imply
  `Ra + Rb₁b₂ = R` (left ideals); explicitly `f = f₂ + g₂f₁λb₂` and `g = g₂g₁`.
-/

namespace OMA.S_mo_87290

/-- The explicit commutative formula, and the quasi-commuting noncommutative statement. -/
theorem main :
    (∀ (R : Type) [CommRing R] (a b₁ b₂ f₁ g₁ f₂ g₂ : R),
      f₁ * a + g₁ * b₁ = 1 → f₂ * a + g₂ * b₂ = 1 →
      (f₁ * a * f₂ + f₁ * g₂ * b₂ + g₁ * b₁ * f₂) * a + (g₁ * g₂) * (b₁ * b₂) = 1) ∧
    (∀ (R : Type) [Ring R] (a b₁ b₂ l : R), a * b₂ = l * b₂ * a →
      (∃ f g : R, f * a + g * b₁ = 1) → (∃ f g : R, f * a + g * b₂ = 1) →
      ∃ f g : R, f * a + g * (b₁ * b₂) = 1) := by
  sorry

end OMA.S_mo_87290
