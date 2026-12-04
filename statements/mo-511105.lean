import Mathlib

/-!
# Whether the following analytic variety is trivial or not

Source: https://mathoverflow.net/questions/511105
Credit: @bufoproover

Let X be the set of all ordered triples (x, y, z) of complex numbers satisfying
sin(x + y) = z, sin(x + z) = y, and sin(y + z) = x simultaneously, where sin
is the complex sine. Is X discrete? The affirmative statement is that every
point of X is isolated in the subspace topology inherited from the usual
product topology on ℂ × ℂ × ℂ.
-/

namespace OMA.S_mo_511105

abbrev X : Type :=
  {p : ℂ × ℂ × ℂ //
    Complex.sin (p.1 + p.2.1) = p.2.2 ∧
    Complex.sin (p.1 + p.2.2) = p.2.1 ∧
    Complex.sin (p.2.1 + p.2.2) = p.1}

theorem main : DiscreteTopology X := by
  sorry

end OMA.S_mo_511105
