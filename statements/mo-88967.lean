import Mathlib

/-!
# Type I versus type II transcendental numbers: a size comparison
Source: https://mathoverflow.net/questions/88967

A transcendental complex number `alpha` is of type I if `alpha ^ beta` is transcendental for every nonzero
algebraic `beta`, and of type II if `alpha ^ beta` is algebraic for some nonzero algebraic `beta`
(complex powers, principal branch). The asker asks for a rigorous way to say that type I numbers are
"more transcendental" than type II numbers.

The claim below makes this precise by size: the set of type II numbers is countable (so it has Lebesgue
measure zero), whereas the set of type I numbers is uncountable, and the set of complex numbers that are
not of type I (algebraic ones together with type II ones) is a Lebesgue null set. So almost every
complex number is of type I, while type II numbers form a countable set.
-/

namespace OMA.S_mo_88967

/-- Type I: transcendental, and every power by a nonzero algebraic number stays transcendental. -/
def TypeI (a : ℂ) : Prop :=
  Transcendental ℤ a ∧ ∀ b : ℂ, b ≠ 0 → IsAlgebraic ℤ b → Transcendental ℤ (a ^ b)

/-- Type II: transcendental, and some power by a nonzero algebraic number is algebraic. -/
def TypeII (a : ℂ) : Prop :=
  Transcendental ℤ a ∧ ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℤ b ∧ IsAlgebraic ℤ (a ^ b)

theorem main :
    {a : ℂ | TypeII a}.Countable ∧ ¬ {a : ℂ | TypeI a}.Countable ∧
      MeasureTheory.volume {a : ℂ | ¬ TypeI a} = 0 := by
  sorry

end OMA.S_mo_88967
