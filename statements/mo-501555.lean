import Mathlib

/-!
# MathOverflow 501555: Almost disjoint sets at higher cardinals

Source: https://mathoverflow.net/questions/501555
Credit: @YevhenDiachenko0

Let `α` be the least limit ordinal such that there is a sequence `(X_i : i < (2^ℵ₀)⁺)` of cofinal
subsets of `α` such that `X_i ∩ X_j` is bounded in `α` for all `i < j < (2^ℵ₀)⁺`. The question asks
what can be said about the cofinality of `α`, and in particular whether it can be countable.
We state the answer to that precise yes/no question ("no"): the least such `α` exists and
`ℵ₀ < cof α`.
Conventions: ordinals are `Ordinal.{0}`; a subset of `α` is a `Set Ordinal` contained in
`Set.Iio α`; `X` is cofinal in `α` if every `β < α` has some `γ ∈ X` with `β ≤ γ`; a set is
bounded in `α` if it is contained in `Set.Iio β` for some `β < α`; the index set is the set of
ordinals below the initial ordinal of the cardinal `(2^ℵ₀)⁺ = Order.succ (2 ^ ℵ₀)`; a limit ordinal
is `Order.IsSuccLimit` (which excludes `0`); `Ordinal.cof` is Mathlib's cofinality.
-/

namespace OMA.S_mo_501555

open Cardinal Ordinal

/-- `X` is a cofinal subset of the ordinal `α`. -/
def IsCofinalSubset (α : Ordinal.{0}) (X : Set Ordinal.{0}) : Prop :=
  X ⊆ Set.Iio α ∧ ∀ β < α, ∃ γ ∈ X, β ≤ γ

/-- There is a sequence `(X_i : i < (2^ℵ₀)⁺)` of cofinal subsets of `α` such that `X_i ∩ X_j` is
bounded in `α` whenever `i < j`. -/
def HasFamily (α : Ordinal.{0}) : Prop :=
  ∃ X : Set.Iio (Order.succ (2 ^ ℵ₀ : Cardinal.{0})).ord → Set Ordinal.{0},
    (∀ i, IsCofinalSubset α (X i)) ∧
    ∀ i j, i < j → ∃ β < α, X i ∩ X j ⊆ Set.Iio β

theorem main :
    ∃ α : Ordinal.{0},
      IsLeast {β : Ordinal.{0} | Order.IsSuccLimit β ∧ HasFamily β} α ∧ ℵ₀ < α.cof := by
  sorry

end OMA.S_mo_501555
