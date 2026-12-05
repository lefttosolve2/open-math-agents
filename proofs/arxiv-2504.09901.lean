import OMAStatements.S_arxiv_2504_09901
import Mathlib

/-!
An explicit solution: `a = (π/3, π/6, π/6, π/2, π/6, π/6)`, `b = (π/6, π/3, π/3, π/3, π/3, π/3)`
and `c = (π/2, π/2, π/2, π/6, π/2, π/2)`. All angles are positive, each triple sums to `π`, and
each of the six edge equations is an identity between rational multiples of `π`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  refine ⟨![Real.pi / 3, Real.pi / 6, Real.pi / 6, Real.pi / 2, Real.pi / 6, Real.pi / 6],
    ![Real.pi / 6, Real.pi / 3, Real.pi / 3, Real.pi / 3, Real.pi / 3, Real.pi / 3],
    ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 6, Real.pi / 2, Real.pi / 2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpi := Real.pi_pos
    intro i
    fin_cases i
    · show 0 < Real.pi / 3 ∧ 0 < Real.pi / 6 ∧ 0 < Real.pi / 2 ∧
        Real.pi / 3 + Real.pi / 6 + Real.pi / 2 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
    · show 0 < Real.pi / 6 ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 2 ∧
        Real.pi / 6 + Real.pi / 3 + Real.pi / 2 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
    · show 0 < Real.pi / 6 ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 2 ∧
        Real.pi / 6 + Real.pi / 3 + Real.pi / 2 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
    · show 0 < Real.pi / 2 ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 6 ∧
        Real.pi / 2 + Real.pi / 3 + Real.pi / 6 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
    · show 0 < Real.pi / 6 ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 2 ∧
        Real.pi / 6 + Real.pi / 3 + Real.pi / 2 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
    · show 0 < Real.pi / 6 ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 2 ∧
        Real.pi / 6 + Real.pi / 3 + Real.pi / 2 = Real.pi
      exact ⟨by positivity, by positivity, by positivity, by ring⟩
  · show Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi
    ring
  · show Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi
    ring
  · show 2 * (Real.pi / 6) + Real.pi / 6 + Real.pi / 3 + Real.pi / 6 + Real.pi / 3 +
      Real.pi / 3 + Real.pi / 6 + Real.pi / 6 = 2 * Real.pi
    ring
  · show Real.pi / 3 + Real.pi / 3 + Real.pi / 3 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi
    ring
  · show Real.pi / 3 + Real.pi / 6 + Real.pi / 6 + 2 * (Real.pi / 6) + Real.pi / 6 +
      Real.pi / 3 + Real.pi / 6 + Real.pi / 3 = 2 * Real.pi
    ring
  · show Real.pi / 3 + Real.pi / 3 + Real.pi / 3 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi
    ring
