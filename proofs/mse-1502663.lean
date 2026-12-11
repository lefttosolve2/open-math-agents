import OMAStatements.S_mse_1502663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1502663.main := by
  intro U hU
  refine ⟨{p | Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U}, Set.to_countable _, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU x hx
    obtain ⟨q1, hq1⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q2, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hsub : Set.Ioo (q1 : ℝ) (q2 : ℝ) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hq1.1, hq2.2]
    simp only [Set.mem_iUnion]
    exact ⟨(q1, q2), hsub, hq1.2, hq2.1⟩
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact hp hxp
