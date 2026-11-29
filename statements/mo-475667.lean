import Mathlib

/-! An arbitrary weight in inclusion–exclusion has an incidence-count
interpretation. An element belonging to m sets contributes the alternating
sum of the weights of the subfamilies of those m sets. Grouping by size turns
that point contribution into a single binomial transform.

Source: https://mathoverflow.net/questions/475667
-/

namespace OMA.S_mo_475667

open Finset
open scoped BigOperators

theorem main :
    ∀ (ι α : Type) [DecidableEq ι] [DecidableEq α]
      (I : Finset ι) (U : Finset α) (A : ι → Finset α) (f : ℕ → ℤ),
      (∀ i ∈ I, A i ⊆ U) →
      (∑ J ∈ I.powerset,
        (-1 : ℤ)^J.card * ((U.filter fun x => ∀ j ∈ J, x ∈ A j).card : ℤ) * f J.card) =
      ∑ x ∈ U, let m := (I.filter fun i => x ∈ A i).card
        ∑ k ∈ range (m + 1), (-1 : ℤ)^k * (m.choose k : ℤ) * f k := by sorry

end OMA.S_mo_475667
