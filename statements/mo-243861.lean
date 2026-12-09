import Mathlib

/-!
# Is each Lindelof closed $\bar G_\delta$-set of a Tychonoff space functionally closed?

Source: https://mathoverflow.net/questions/243861
Credit: @nlhoahiep

Question, as the source states it: "Problem. Is every Lindelof (cosmic) $\bar G_\delta$-set $F$ in
a Tychonoff space $X$ functionally closed?"

Conventions (standard readings, matching the source definitions):
* A Tychonoff space is a `T35Space` (completely regular and $T_0$, hence $T_1$ and Hausdorff),
  quantified over an arbitrary universe `u` (`X : Type u`).
* A Lindelöf subset `F : Set X` is formalized with Mathlib's `IsLindelof F` (every open cover of
  `F` has a countable subcover, equivalently `F` is Lindelöf in the subspace topology). Following
  the title and the main question outside parentheses, `main` states the Lindelöf version (the
  parenthetical cosmic case is a special case since every cosmic space is Lindelöf).
* A $\bar G_\delta$-set (`IsBarGDelta F`) is a subset `F : Set X` such that
  `F = ⋂ n : ℕ, U n = ⋂ n : ℕ, closure (U n)` for some sequence of open sets `U : ℕ → Set X`
  (indexing by `ℕ` for `ω`). Any such set is automatically closed as an intersection of closures,
  so no separate `IsClosed F` hypothesis is needed.
* A functionally closed set (`IsFunctionallyClosed F`) is a subset `F : Set X` such that
  `F = f ⁻¹' {0}` for some continuous function `f : X → unitInterval`, where `unitInterval` is
  `Set.Icc (0 : ℝ) 1` with the subspace topology.

`main` states the positive answer.
-/

namespace OMA.S_mo_243861

universe u

/-- A subset `F` of a topological space `X` is functionally closed if `F = f ⁻¹' {0}` for some
continuous map `f : X → unitInterval`. -/
def IsFunctionallyClosed {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ f : X → unitInterval, Continuous f ∧ F = f ⁻¹' {0}

/-- A subset `F` of a topological space `X` is a `\bar G_\delta`-set if
`F = ⋂ n : ℕ, U n = ⋂ n : ℕ, closure (U n)` for some sequence of open sets `U : ℕ → Set X`. -/
def IsBarGDelta {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ F = (⋂ n, U n) ∧ F = (⋂ n, closure (U n))

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X] (F : Set X),
      IsLindelof F → IsBarGDelta F → IsFunctionallyClosed F := by
  sorry

end OMA.S_mo_243861
