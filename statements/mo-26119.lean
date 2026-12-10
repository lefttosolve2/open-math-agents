import Mathlib

namespace OMA.S_mo_26119

/-- Banach's Fixed Point Theorem: every contraction mapping on a nonempty complete metric space
has a unique fixed point. -/
theorem main :
    ∀ {α : Type} [MetricSpace α] [Nonempty α] [CompleteSpace α] {K : NNReal} (f : α → α),
      ContractingWith K f → ∃! x : α, f x = x := by
  sorry

end OMA.S_mo_26119
