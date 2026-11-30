import Mathlib

/-!
# The nerve of the category of sets requires a larger universe

MathOverflow 59786, Classifying space of large category?
https://mathoverflow.net/a/59792

The nerve of the category of all types in universe u has no realization as
a simplicial set in universe u: even its vertices cannot be resized to u.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace OMA.S_mo_59786

theorem main :
    ¬ Small.{u} ((nerve (Type u)).obj (op ⦋0⦌)) := by
  sorry

end OMA.S_mo_59786
