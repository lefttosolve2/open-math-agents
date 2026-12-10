import Mathlib

namespace OMA.S_mo_142454

/-- Hall's Marriage Theorem: a finite family of finite sets `t : ι → Finset α` admits an
injective system of distinct representatives if every subfamily of size `k` has union of
size at least `k`. -/
theorem main :
    ∀ {ι α : Type} [Fintype ι] [DecidableEq α] (t : ι → Finset α),
      (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) →
        ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  sorry

end OMA.S_mo_142454
