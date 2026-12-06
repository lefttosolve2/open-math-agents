import OMAStatements.S_mo_267607

open OMA.S_mo_267607

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  constructor
  · constructor
    · intro h
      have hh := h 1 1
      norm_num [V] at hh
      linarith
    · intro hlam x y
      dsimp [V]
      have h1 : 0 ≤ (x^2-y^2)^2 := sq_nonneg _
      have h2 : 0 ≤ (2-lam)*(x^2*y^2) := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
  · intro hlam M
    let t : ℝ := max 1 ((|M|+1)/(lam-2))
    have ht : 1 ≤ t := le_max_left _ _
    have htbound : (|M|+1)/(lam-2) ≤ t := le_max_right _ _
    have hpos : 0 < lam-2 := by linarith
    have hbound : |M|+1 ≤ (lam-2)*t := by simpa [mul_comm] using (div_le_iff₀ hpos).mp htbound
    have ht2 : t ≤ t^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t-1)]
    have ht4 : t^2 ≤ t^4 := by nlinarith [mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ t^2-1)]
    have hmul : 0 ≤ (lam-2)*(t^4-t) := mul_nonneg (le_of_lt hpos) (by linarith)
    refine ⟨t,t,?_⟩
    have he : V lam t t = -(lam-2)*t^4 := by dsimp [V]; ring
    rw [he]
    nlinarith [neg_abs_le M]