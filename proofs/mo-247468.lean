import OMAStatements.S_mo_247468
import Mathlib

-- Problem: mo-247468, w = (1 - mu)/s has the least absolute value among w with |w s - 1| <= mu
-- Upstream: formal-conjectures statements/mo-247468.lean:0 (declaration OMA.S_mo_247468.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  have hs' : s ≠ 0 := hs.ne'
  constructor
  · have h : (1 - μ) / s * s - 1 = -μ := by
      field_simp
      ring
    rw [h, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have h1 := (abs_le.mp hw).1
    have h2 : (1 - μ) / s ≤ w := by
      rw [div_le_iff₀ hs]
      linarith
    have h3 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h3]
    exact h2.trans (le_abs_self w)
