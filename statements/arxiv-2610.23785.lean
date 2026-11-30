import Mathlib

/-!
# A counterexample to the power Hornich–Hlawka inequality
Seokbin Lee, Constructions and reductions on the Hornich-Hlawka inequality and
its generalizations, Theorem 7.3: in every real normed space, any nonzero x
violates the α-power inequality for α > 2 when the triple is (x,x,-x).

Source: https://arxiv.org/abs/2610.23785, Theorem 7.3
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_23785

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (α : ℝ), x ≠ 0 → 2 < α →
    ‖x‖ ^ α + ‖x‖ ^ α + ‖-x‖ ^ α + ‖x+x-x‖ ^ α <
      ‖x+x‖ ^ α + ‖x-x‖ ^ α + ‖-x+x‖ ^ α := by sorry

end OMA.S_arxiv_2610_23785