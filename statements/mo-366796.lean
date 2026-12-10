import Mathlib

namespace OMA.S_mo_366796

/-- Hall's Marriage Theorem for finite families of finite sets: if every finite subfamily `s`
has union of size at least `|s|`, then there exists an injective system of distinct
representatives. -/
theorem main :
    ∀ {ι α : Type} [DecidableEq α] (t : ι → Finset α),
      (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) →
      ∃ f : ι → α, Function.Injective f ∧ ∀ x : ι, f x ∈ t x := by
  sorry

end OMA.S_mo_366796
