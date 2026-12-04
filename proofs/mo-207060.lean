import OMAStatements.S_mo_207060

-- Problem: mo-207060
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq h1 h2
  have hc : crossProduct ω (p - q) = 0 := by
    rw [map_sub]
    have e1 : crossProduct ω p = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    have e2 : crossProduct ω q = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    rw [e1, e2, sub_self]
  refine ⟨hc, fun hli => ?_⟩
  rw [LinearIndependent.pair_iff] at hli
  have hd : p - q ≠ 0 := sub_ne_zero.2 hpq
  rw [cross_apply] at hc
  have h0 := congrFun hc 0
  have h1' := congrFun hc 1
  have h2' := congrFun hc 2
  simp at h0 h1' h2'
  apply hd
  funext i
  by_contra hi
  have h5 := hli ((p - q) i) (-(ω i)) (by
     funext j
     fin_cases i <;> fin_cases j <;> simp <;> linarith)
  exact hi h5.1
