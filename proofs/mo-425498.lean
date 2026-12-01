import OMAStatements.S_mo_425498

private theorem sameSign (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ a*u+b*u = a*x+b*y := by
  have h : 0 ≤ a+b := by positivity
  rcases h.eq_or_lt with hz | hz
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    exact ⟨0, by norm_num, by norm_num, by simp [ha',hb']⟩
  · have hp : 0 < a+b := hz
    refine ⟨(a*x+b*y)/(a+b), ?_, ?_, ?_⟩
    · exact div_nonneg (by positivity) hp.le
    · apply (div_le_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
    · field_simp [hp.ne'] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx hx' hy hy'
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · obtain ⟨u, h0, h1, h⟩ := sameSign a b x y ha hb hx hx' hy hy'
      exact ⟨u,u,h0,h1,h0,h1,Or.inl rfl,h⟩
    · obtain ⟨u, h0, h1, h⟩ := sameSign a (-b) x (1-y) ha (by linarith) hx hx' (by linarith) (by linarith)
      exact ⟨u,1-u,h0,h1,by linarith,by linarith,Or.inr (by ring),by linarith⟩
    · obtain ⟨u, h0, h1, h⟩ := sameSign (-a) b (1-x) y (by linarith) hb (by linarith) (by linarith) hy hy'
      exact ⟨1-u,u,by linarith,by linarith,h0,h1,Or.inr (by ring),by linarith⟩
    · obtain ⟨u, h0, h1, h⟩ := sameSign (-a) (-b) x y (by linarith) (by linarith) hx hx' hy hy'
      exact ⟨u,u,h0,h1,h0,h1,Or.inl rfl,by linarith⟩
  · have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]