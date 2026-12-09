import Mathlib

/-!
# A semigroup with bijective left and right translations is a group
Source: https://mathoverflow.net/questions/386995
The asker recalls that a semigroup S in which every left translation x -> a * x and every
right translation x -> x * a is bijective is actually a group. The claim below makes this
precise: such a nonempty semigroup has a two-sided identity element and every element has a
two-sided inverse with respect to it (so the operation makes S a group).
-/

namespace OMA.S_mo_386995

theorem main : ∀ (S : Type) [Semigroup S] [Nonempty S],
    (∀ a : S, Function.Bijective (fun x : S => a * x)) →
    (∀ a : S, Function.Bijective (fun x : S => x * a)) →
    ∃ e : S, (∀ x : S, e * x = x ∧ x * e = x) ∧ ∀ x : S, ∃ y : S, x * y = e ∧ y * x = e := by
  sorry

end OMA.S_mo_386995
