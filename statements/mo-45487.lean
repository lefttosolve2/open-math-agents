import Mathlib

namespace OMA.S_mo_45487

/-- Compactness Theorem for First-Order Logic: a first-order theory `T` is satisfiable
if and only if every finite subtheory of `T` is satisfiable. -/
theorem main :
    ∀ {L : FirstOrder.Language} {T : L.Theory},
      T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  sorry

end OMA.S_mo_45487
