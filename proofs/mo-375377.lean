import OMAStatements.S_mo_375377

open Cardinal Module

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  constructor
  · intro V _ _ _
    exact (bijective_dual_eval ℂ V).2
  · intro hs
    have h : ℵ₀ ≤ Module.rank ℂ (ℕ →₀ ℂ) := by
      rw [rank_finsupp_self']
      simp
    have h₁ := rank_lt_rank_dual h
    have h₂ := rank_lt_rank_dual (h.trans h₁.le)
    exact (not_le_of_gt (lt_trans h₁ h₂))
      ((Module.Dual.eval ℂ (ℕ →₀ ℂ)).rank_le_of_surjective hs)
