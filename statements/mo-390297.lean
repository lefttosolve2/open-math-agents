import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Partitioning a set of consecutive nonnegative integers into distinct pairs

Source: https://mathoverflow.net/questions/390297
Credit: @gawydion

Let `k = 2m` be a positive even integer, and consider the `k` consecutive integers
`{2, 3, ..., k + 1}`. Given a set `D` of `m` distinct differences in `{1, 2, ..., k}`, the
question asks whether `{2, 3, ..., k + 1}` can always be partitioned into `m` disjoint pairs
`(aᵢ, bᵢ)` whose differences modulo `k + 1` match the `m` elements of `D`.
-/

namespace OMA.S_mo_390297

theorem main :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ D : Finset ℕ,
        D ⊆ Finset.Icc 1 (2 * m) →
        D.card = m →
        ∃ (a b d : Fin m → ℕ),
          Function.Injective a ∧
          Function.Injective b ∧
          Disjoint (Finset.image a Finset.univ) (Finset.image b Finset.univ) ∧
          Finset.image a Finset.univ ∪ Finset.image b Finset.univ = Finset.Icc 2 (2 * m + 1) ∧
          Finset.image d Finset.univ = D ∧
          ∀ i : Fin m,
            (a i : ZMod (2 * m + 1)) - (b i : ZMod (2 * m + 1)) = (d i : ZMod (2 * m + 1)) := by
  sorry

end OMA.S_mo_390297
