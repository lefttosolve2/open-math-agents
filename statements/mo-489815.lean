import Mathlib

/-!
Source: https://mathoverflow.net/questions/489815
Credit: @kent234535

Scope: the main question about all sufficiently large source-model cardinals.
The theorem strengthens a negative answer by finding arbitrarily large
source-model initial ordinals that are strictly increased.

For an elementary embedding from V to a transitive inner model M, `map` is
its restriction to the ordinals. `targetOmega` enumerates the infinite
initial ordinals of M in increasing order. The relation in `map_omega` is
first-order elementarity for the aleph enumeration. Zero, successor and
ordinal addition are absolute between the two models. The target enumeration
is allowed to differ from the source enumeration `Ordinal.omega`.
-/

open Ordinal

namespace OMA.S_mo_489815

universe u

/-- The ordinal data supplied by an elementary embedding into a transitive
    inner model. No agreement on cardinals is assumed. -/
structure OrdinalRestriction where
  map : Ordinal.{u} ↪o Ordinal.{u}
  targetOmega : Ordinal.{u} ↪o Ordinal.{u}
  map_zero : map 0 = 0
  map_succ : ∀ a, map (Order.succ a) = Order.succ (map a)
  map_add : ∀ a b, map (a + b) = map a + map b
  map_omega : ∀ a, map (Ordinal.omega a) = targetOmega (map a)

def IsCritical (j : OrdinalRestriction.{u}) (κ : Ordinal.{u}) : Prop :=
  j.map κ ≠ κ ∧ ∀ a < κ, j.map a = a

theorem main :
    ∀ (j : OrdinalRestriction.{u}) (κ : Ordinal.{u}), IsCritical j κ →
      ∀ bound : Ordinal.{u},
        ∃ a : Ordinal.{u}, Ordinal.IsInitial a ∧ bound < a ∧ a < j.map a := by
  sorry

end OMA.S_mo_489815
