import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Is each Lindelof bar-G_delta set of a Tychonoff space functionally closed?

Source: https://mathoverflow.net/questions/243861
Credit: @gawydion

A subset `F` of a topological space `X` is functionally closed if `F = f⁻¹({0})` for some
continuous function `f : X → [0, 1]`. It is called a `bar-G_delta`-set if there exist open
sets `Uₙ` (`n ∈ ℕ`) such that `F = ⋂ₙ Uₙ = ⋂ₙ closure (Uₙ)`. The question asks whether every
Lindelof `bar-G_delta`-set in a Tychonoff (`T35Space`) space `X` is functionally closed.
-/

namespace OMA.S_mo_243861

/-- A subset `F ⊆ X` is a `bar-G_delta`-set if it is both the intersection of a sequence of
open sets and the intersection of their closures. -/
def IsBarGDelta {X : Type} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ U : ℕ → Set X,
    (∀ n : ℕ, IsOpen (U n)) ∧
    F = ⋂ n : ℕ, U n ∧
    F = ⋂ n : ℕ, closure (U n)

/-- A subset `F ⊆ X` is functionally closed if it is the zero set of a continuous map
`f : X → [0, 1]`. -/
def IsFunctionallyClosed {X : Type} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ f : X → ℝ,
    Continuous f ∧
    (∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    F = {x : X | f x = 0}

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T35Space X] (F : Set X),
      IsLindelof F →
      IsBarGDelta F →
      IsFunctionallyClosed F := by
  sorry

end OMA.S_mo_243861
