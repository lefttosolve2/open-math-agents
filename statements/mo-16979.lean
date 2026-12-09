import Mathlib

/-!
# Coloring Cartesian Products with Constraints
Source: https://mathoverflow.net/questions/16979
Credit: @matthewalbert-tech

For finite sets `X`, `Y` and families `T_X` of subsets of `X`, `T_Y` of subsets of `Y`
('tolerable' sets), a lax `(T_X, T_Y)`-coloring is a pair of sets `(A, B)` with
`A ∪ B = X × Y` (not necessarily disjoint) such that for every `x ∈ X` the row
`{y | (x, y) ∈ A}` lies in `T_Y`, and for every `y ∈ Y` the column `{x | (x, y) ∈ B}` lies in `T_X`.

The source gives the trivial necessary condition: at least one of
* for every `S ⊆ X` some tolerable `A ∈ T_X` contains at least half the elements of `S`
  (`|S| ≤ 2 |A ∩ S|`), or
* the same statement for `Y`, `T_Y`,
and asks 'Is this sufficient?'. That precise yes/no question is what is stated here: the condition
implies that a lax coloring exists, for all finite `X`, `Y` and all `T_X`, `T_Y`. The
open-ended follow-ups ('Are there any other known necessary conditions? Sufficient conditions?')
and the algorithmic question are not formalized.

Sanity check: `X = {x}`, `T_X = {∅}`, `Y = {y₁, y₂}`, `T_Y = {∅, {y₁}, {y₂}}` (both families
closed under subsets). The `Y` condition holds (`S = Y` is half-covered by `{y₁}`), but every
column must be empty, so `A = X × Y` and the row of `x` is `Y ∉ T_Y`: no lax coloring.
So the expected answer is no.
-/

namespace OMA.S_mo_16979

/-- For every `S`, some tolerable set contains at least half the elements of `S`. -/
def HalfCond {α : Type} (T : Set (Set α)) : Prop :=
  ∀ S : Set α, ∃ A ∈ T, S.ncard ≤ 2 * (A ∩ S).ncard

/-- `(A, B)` is a lax `(TX, TY)`-coloring of `X × Y`. -/
def IsLaxColoring {X Y : Type} (TX : Set (Set X)) (TY : Set (Set Y)) (A B : Set (X × Y)) :
    Prop :=
  A ∪ B = Set.univ ∧ (∀ x : X, {y | (x, y) ∈ A} ∈ TY) ∧ ∀ y : Y, {x | (x, y) ∈ B} ∈ TX

theorem main :
    ∀ (X Y : Type) [Finite X] [Finite Y] (TX : Set (Set X)) (TY : Set (Set Y)),
      (HalfCond TX ∨ HalfCond TY) → ∃ A B : Set (X × Y), IsLaxColoring TX TY A B := by
  sorry

end OMA.S_mo_16979
