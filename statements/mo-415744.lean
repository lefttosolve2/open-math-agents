import Mathlib

namespace OMA.S_mo_415744

/-- Banach Fixed Point Theorem (Contraction Mapping Theorem): every contracting map on a
nonempty complete metric space has a unique fixed point. -/
theorem main :
    ∀ {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : NNReal} {f : α → α},
      ContractingWith K f → ∃! x : α, Function.IsFixedPt f x := by
  sorry

end OMA.S_mo_415744
