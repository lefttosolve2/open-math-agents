import OMAStatements.S_mo_364992
import Mathlib


-- Problem: Two closed lagrangians embedded in $\mathbb{R}^{2n}$ can be shifted and perturbed to intersect at two points
-- Upstream: formal-conjectures statements/mo-364992.lean:0 (declaration OMA.S_mo_364992.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d^2/4 := by nlinarith
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  have hs := Real.sq_sqrt hpos.le
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d/2 := by
      have h3 : d * (2*x - d) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    have hy : y^2 = (Real.sqrt (1-d^2/4))^2 := by
      rw [hs]
      rw [hx] at h1
      linear_combination h1
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hy
  · rintro ⟨hx, hy⟩
    have hy2 : y^2 = 1 - d^2/4 := by
      rcases hy with h | h
      · rw [h, hs]
      · rw [h, neg_sq, hs]
    rw [hx]
    constructor
    · linear_combination hy2
    · linear_combination hy2

