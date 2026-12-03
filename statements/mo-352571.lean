import Mathlib

/-!
# When is the homotopy category of an accessible infinity-category accessible?

Source: https://mathoverflow.net/questions/352571
Credit: @pankajarm

What is stated:
We formalize the negative theorem answering the asker's question in the specifically highlighted
case of the derived category of modules over a ring: for any commutative ring `R` containing an
element `r` that is neither a zero-divisor nor a unit (as in any commutative ring of positive
Krull dimension such as the integers or a polynomial ring over a field), the unbounded derived
category `DerivedCategory (ModuleCat.{0} R)` of `R`-modules is neither concrete (it admits no
faithful functor to `Type 0`) nor accessible (`IsAccessibleCategory.{0}`).

Reading choices:
- The homotopy category `ho(D(R))` of the derived infinity-category of a ring `R` is represented
  by Mathlib's unbounded derived category `DerivedCategory (ModuleCat.{0} R)`, equipped with the
  standard localization instance `HasDerivedCategory.standard (ModuleCat.{0} R)` (any other
  localization at quasi-isomorphisms is canonically equivalent to it).
- Concreteness is expressed as the existence of a faithful functor
  `F : DerivedCategory (ModuleCat.{0} R) ⥤ Type 0`.
- Accessibility is expressed via Mathlib's `CategoryTheory.IsAccessibleCategory.{0}`.
- We restrict to commutative rings `R` with a non-unit non-zero-divisor `r : R` (where left and
  right multiplication coincide and `R / (r)` is `r`-torsion; the noncommutative wording in the
  source answer assumes `r` acts on both sides).

Asks left out:
- General characterizations of when the homotopy category of an arbitrary accessible
  infinity-category is accessible, and whether `C → ho(C)` is accessible when `ho(C)` is.
- The noncommutative generalization beyond central regular non-units and the abstract
  t-structure generalization in the second answer.

How the source settles it:
Following Freyd's method (as adapted in the first answer), for each ordinal `α` we construct
`R`-modules `E α` and `N α` (with a canonical quotient `E α ↠ N α`) from finite subsets of
`Set.Iio α` with relations `[s \ {min s}] = r • [s]` (and `r • [∅] = 0` in `N α`).
Using `Localization.Away r` we show `j_α : R → E α` (`1 ↦ [∅]`) is injective and `[∅] ≠ 0`
in `N α`, while transfinite induction gives `[∅] ∈ r^α E α` and `r^(α + 1) N α = 0`.
In the derived category, the connecting morphism `u_β : (E β / R) ⟶ R[1]` of the short exact
sequence `0 → R → E β → E β / R → 0` composes with `f_α : R[1] → N α[1]` (`1 ↦ [∅]`) to `0`
if and only if `f_α` factors through `j_β`, which holds for `α = β` but fails for `α < β`.
A faithful functor to `Type 0`, or a small dense subcategory of `κ`-presentable objects (using
`K`-injective resolutions to show `Hom(G, R[1])` is `0`-small), yields by pigeonhole two
ordinals `α < β` for which `u ≫ f_α = 0 ↔ u ≫ f_β = 0`, contradiction.
-/

namespace OMA.S_mo_352571

open CategoryTheory

theorem main :
    ∀ (R : Type 0) [CommRing R]
      (r : R) (_ : ∀ x : R, r * x = 0 → x = 0) (_ : ¬ IsUnit r),
      letI := HasDerivedCategory.standard (ModuleCat.{0} R)
      (¬ ∃ (F : DerivedCategory (ModuleCat.{0} R) ⥤ Type 0), F.Faithful) ∧
      ¬ IsAccessibleCategory.{0} (DerivedCategory (ModuleCat.{0} R)) := by
  sorry

end OMA.S_mo_352571
