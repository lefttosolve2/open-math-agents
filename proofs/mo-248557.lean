import OMAStatements.S_mo_248557

-- Problem: Non-convex optimization problem involving minimum spanning trees
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_248557.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  constructor
  · intro x y
    have h1 : dist p q ≤ dist x p + dist x y + dist y q := by
      have t1 : dist p q ≤ dist p x + dist x q := dist_triangle _ _ _
      have t2 : dist x q ≤ dist x y + dist y q := dist_triangle _ _ _
      rw [dist_comm p x] at t1
      linarith
    have hm : 0 ≤ min a b := le_min ha hb
    have e0 := mul_le_mul_of_nonneg_left h1 hm
    have e1 := mul_le_mul_of_nonneg_right (min_le_left a b) (dist_nonneg (x := x) (y := y))
    have e2 := mul_le_mul_of_nonneg_right (min_le_right a b)
      (add_nonneg (dist_nonneg (x := x) (y := p)) (dist_nonneg (x := y) (y := q)))
    nlinarith [e0, e1, e2]
  · rcases le_total a b with h | h
    · exact ⟨p, q, by simp [min_eq_left h]⟩
    · exact ⟨p, p, by simp [min_eq_right h]⟩
