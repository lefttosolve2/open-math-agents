import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib.Tactic

/-!
# Degree split of the small-degree lemniscate bound

This does not prove Erdős Problem 114. The parent hypothesis H4 is the range
3 ≤ n ≤ 27. The two published arguments for that range are different:

* degree 3 is Dahlke's cubic calculation
* degrees 4 through 27 are Zhang, Sections 8–14 of arXiv:2611.12830

H1 and H2 are those two obligations. The proof below only dispatches on the degree.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1

/-- Dahlke's cubic case: one monic cubic, all critical values on the unit circle,
at least two of them distinct. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 3 →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ 3 - 1)

/-- Zhang's range 4 ≤ n ≤ 27, under the same unit-critical-value hypotheses. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H4 := by
  intro hCubic hRest n hn3 hn27 q hq hdeg hunit htwo
  by_cases h3 : n = 3
  · subst h3
    exact hCubic q hq hdeg hunit htwo
  · have h4 : 4 ≤ n := by omega
    exact hRest n h4 hn27 q hq hdeg hunit htwo

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1
