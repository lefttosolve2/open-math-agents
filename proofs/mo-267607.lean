import OMAStatements.S_mo_267607

-- Problem: mo-267607
-- Upstream: formal-conjectures statements/mo-267607.lean (declaration OMA.S_mo_267607.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. V = (x^2-y^2)^2 + (2-lam) x^2 y^2; for lam > 2, V(t,t) = (2-lam) t^4 is unbounded below.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · have := h 1 1
    simp only [OMA.S_mo_267607.V] at this
    linarith
  · simp only [OMA.S_mo_267607.V]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2),
      mul_nonneg (sub_nonneg.2 h) (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  · have hc0 : 0 < lam - 2 := by linarith
    have hq : (lam - 2) * ((|M| + 1) / (lam - 2)) = |M| + 1 := by field_simp
    have hq0 : 0 ≤ (|M| + 1) / (lam - 2) := by positivity
    set t := (|M| + 1) / (lam - 2) + 1 with ht
    have ht1 : 1 ≤ t := by linarith
    have ht4 : t ≤ t ^ 4 := by
      have h2 : t ≤ t ^ 2 := by nlinarith
      nlinarith
    refine ⟨t, t, ?_⟩
    simp only [OMA.S_mo_267607.V]
    have hm := neg_abs_le M
    nlinarith [mul_le_mul_of_nonneg_left ht4 hc0.le]
