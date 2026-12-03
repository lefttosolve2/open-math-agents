import OMAStatements.S_mo_99685

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro hc e he
    have hval : ∀ x, e x = 0 ∨ e x = 1 := by
      intro x
      have h1 : e x * e x = e x := by
        have := congrArg (fun f : C(X, ℝ) => f x) he
        simpa using this
      have h2 : e x * (e x - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hs : IsClopen {x | e x = 1} := by
      refine ⟨isClosed_eq e.continuous continuous_const, ?_⟩
      have : {x | e x = 1} = e ⁻¹' Set.Ioi (1 / 2) := by
        ext x
        rcases hval x with h | h <;> simp [h] <;> norm_num
      rw [this]
      exact isOpen_Ioi.preimage e.continuous
    rcases hc _ hs with h | h
    · left
      ext x
      rcases hval x with h' | h'
      · simp [h']
      · exfalso
        have : x ∈ {x | e x = 1} := h'
        rw [h] at this
        exact this
    · right
      ext x
      have : x ∈ {x | e x = 1} := by rw [h]; trivial
      simpa using this
  · intro h s hs
    classical
    let e : C(X, ℝ) := ⟨s.indicator 1, hs.continuous_indicator continuous_const⟩
    have he : e * e = e := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, e, Set.indicator]
      split_ifs <;> simp
    rcases h e he with h0 | h1
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := congrArg (fun f : C(X, ℝ) => f x) h0
      simp [e, hx] at this
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have := congrArg (fun f : C(X, ℝ) => f x) h1
      simp [e, hx] at this
