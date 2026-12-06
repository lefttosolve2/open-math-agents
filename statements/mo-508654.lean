import Mathlib

/-!
# A weak diamond principle

MathOverflow question 508654 by Jayde SM, https://mathoverflow.net/questions/508654
Formalization by @SudoMichel.

The author's follow-up identifies the remaining interval `2 ^< κ < lam < 2 ^ κ`.
We state the affirmative side of that question in the usual setting of an uncountable
regular `κ`. https://mathoverflow.net/questions/508654#comment1325366_508654
-/

namespace OMA.S_mo_508654

universe u

open Cardinal Set

/-- `κ.ord.ToType` is the well-ordered set of ordinals below the initial ordinal of `κ`.
The sequence can depend on the family, and must guess each member on a stationary set. -/
def WeakDiamond (κ lam : Cardinal.{u}) : Prop :=
  ∀ family : Set (Set κ.ord.ToType), Cardinal.mk ↥family ≤ lam →
    ∃ guesses : κ.ord.ToType → Set κ.ord.ToType,
      (∀ α, guesses α ⊆ Iio α) ∧
      ∀ B ∈ family, IsStationary {α | B ∩ Iio α = guesses α}

theorem main : ∀ κ lam : Cardinal.{u}, ℵ₀ < κ → κ.IsRegular →
    (2 : Cardinal.{u}) ^< κ < lam → lam < (2 : Cardinal.{u}) ^ κ → WeakDiamond κ lam := by
  sorry

end OMA.S_mo_508654
