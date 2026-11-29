import Mathlib

/-!
# Truncated coefficient norm versus supremum norm on the unit disc
Source: https://mathoverflow.net/questions/426978
-/

namespace OMA.S_mo_426978

theorem main : ¬ ∃ C : ℝ, 0 < C ∧ ∀ p : Polynomial ℂ,
    p.sum (fun k a ↦ if k = 0 then 0 else ‖a‖) ≤
      C * sSup {r : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ r = ‖p.eval z‖} := by sorry

end OMA.S_mo_426978
