import OMAStatements.S_arxiv_2407_01341
import Mathlib

/-!
# arXiv 2407.01341: the strict tangent inequality fails for symmetric endpoints

With `h = (b - a)/2`, `tan b - tan a = sin(b - a)/(cos a cos b)` and
`cos a cos b = cos² h - (1 - cos(a + b))/2`, so the inequality is strict exactly when
`a + b ≠ 0`. For `a = -π/4`, `b = π/4` both sides equal `2`, so the strict inequality
stated for all `-π/2 < a < b < π/2` is false (the non-strict version holds).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_01341.main) := by
  intro h
  have := h (-(Real.pi / 4)) (Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have e : (Real.pi / 4 - -(Real.pi / 4)) / 2 = Real.pi / 4 := by ring
  rw [e, Real.tan_neg, Real.tan_pi_div_four] at this
  norm_num at this
