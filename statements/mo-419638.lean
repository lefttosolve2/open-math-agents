import Mathlib

/-!
# Limitation of size for proper classes

MathOverflow question 419638 and answer 419751.
https://mathoverflow.net/questions/419638

In the universe-indexed ZFC set model with arbitrary classes, every proper class has a
class bijection with the universal class. Thus no proper class is strictly larger
than another under comparison by class bijections and injections.
-/

universe u

namespace OMA.S_mo_419638

theorem main : ∀ C : Class.{u}, C ∉ Class.univ →
    Nonempty ({x : ZFSet.{u} // C x} ≃ ZFSet.{u}) := by
  sorry

end OMA.S_mo_419638
