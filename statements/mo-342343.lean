import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.Basic

/-!
# On certain order-automorphisms of the rationals

Source: https://mathoverflow.net/questions/342343
Credit: @thijsmissiaen

Let `A ⊆ ℚ` be a subset such that, equipped with the induced order `≤`, `(A, ≤)` is a
nontrivial dense linear order (so `A` has at least two elements and between any two
elements of `A` there is a third element of `A`), and suppose that `ℚ \ A` is infinite.
The question asks whether there always exists an order-automorphism `α : ℚ ≃o ℚ` such
that `A ⊆ α '' A` and `α '' A ≠ A`.

Note: `A.Nontrivial` is included because in Mathlib `DenselyOrdered` is vacuously true
for empty and singleton sets, whereas a dense linear order is required to have at least
two elements (and for `|A| ≤ 1` no bijection can map `A` onto a strict superset of `A`).
-/

namespace OMA.S_mo_342343

/-- For every subset `A ⊆ ℚ` that forms a nontrivial dense linear order under the
induced order and has infinite complement in `ℚ`, there exists an order-automorphism
`α` of `(ℚ, ≤)` such that `A ⊂ α(A)`. -/
theorem main :
    ∀ A : Set ℚ,
      A.Nontrivial →
      (∀ x ∈ A, ∀ y ∈ A, x < y → ∃ z ∈ A, x < z ∧ z < y) →
      Aᶜ.Infinite →
      ∃ α : ℚ ≃o ℚ, A ⊆ α '' A ∧ α '' A ≠ A := by
  sorry

end OMA.S_mo_342343
