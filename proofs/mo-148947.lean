import OMAStatements.S_mo_148947

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hbound hvar
  have hdist (s t : ℝ) : c * dist (x s) (x t)^2 ≤ B * |s-t| := by
    have hs := hvar s (x t)
    have ht := hvar t (x s)
    rw [dist_comm] at ht
    have hprod : 2*c*dist (x s) (x t)^2 ≤ (s-t)*(g (x t)-g (x s)) := by nlinarith
    have hsub : |g (x t)-g (x s)| ≤ 2*B :=
      (abs_sub _ _).trans (by linarith [hbound (x t),hbound (x s)])
    have he : (s-t)*(g (x t)-g (x s)) ≤ |s-t| * (2*B) := calc
      _ ≤ |(s-t)*(g (x t)-g (x s))| := le_abs_self _
      _ = |s-t| * |g (x t)-g (x s)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
    nlinarith [hprod.trans he]
  rw [Metric.continuous_iff]
  intro t ε hε
  have hden : 0 < B+1 := by linarith
  let δ := c*ε^2/(B+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun s hs => ?_⟩
  rw [Real.dist_eq] at hs
  have hd := hdist s t
  have hbs := mul_le_mul_of_nonneg_left hs.le hB
  have hδeq : (B+1)*δ = c*ε^2 := by
    dsimp [δ]
    field_simp
  have hh : c*dist (x s) (x t)^2 < c*ε^2 := by nlinarith
  by_contra! hv
  have hsq := mul_self_le_mul_self hε.le hv
  nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
