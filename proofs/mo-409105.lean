import OMAStatements.S_mo_409105

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall]
  constructor
  · intro h
    refine h 0 1 ?_
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs] <;> linarith [abs_nonneg (a 0), abs_nonneg (a 1)]
  · intro hy x r hsub
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hy
    have e : ∀ v : Fin 2 → ℝ, |v 0| + |v 1| ≤ 1 → ∀ i, |v i - x i| ≤ r := by
      intro v hv i
      have := hsub hv
      rw [Metric.mem_closedBall, dist_pi_le_iff (le_trans dist_nonneg this)] at this
      have := this i
      rwa [Real.dist_eq] at this
    have hr : 0 ≤ r := le_trans (abs_nonneg _) (e 0 (by simp) 0)
    rw [dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    have hyi := hy i
    rw [Real.norm_eq_abs] at hyi
    fin_cases i
    · have p1 := e ![1, 0] (by simp) 0
      have p2 := e ![-1, 0] (by simp) 0
      simp only [Matrix.cons_val_zero] at p1 p2
      simp only [Fin.zero_eta] at hyi ⊢
      rw [abs_le] at p1 p2 hyi ⊢
      constructor <;> linarith
    · have p1 := e ![0, 1] (by simp) 1
      have p2 := e ![0, -1] (by simp) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at p1 p2
      simp only [Fin.mk_one] at hyi ⊢
      rw [abs_le] at p1 p2 hyi ⊢
      constructor <;> linarith
