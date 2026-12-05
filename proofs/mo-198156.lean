import OMAStatements.S_mo_198156

namespace OMA.P_mo_198156

theorem solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro x y hxy
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      have hx2 : x ^ 2 = 1 := by nlinarith
      have hfac : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨Or.inl (by linarith), hy0⟩
      · exact ⟨Or.inr (by linarith), hy0⟩
    · rintro ⟨_, rfl⟩
      ring

end OMA.P_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main :=
  OMA.P_mo_198156.solution
