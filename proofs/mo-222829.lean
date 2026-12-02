import OMAStatements.S_mo_222829

open Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_222829.main := by
  intro h
  let X : Set (Fin 1 → ℝ) := {0}
  have hX : IsCompact X := isCompact_singleton
  have hzero : volume.restrict X = (0 : Measure (Fin 1 → ℝ)) := by
    apply Measure.restrict_eq_zero.mpr
    exact measure_singleton 0
  have hbest := h 1 X hX (fun _ => 1) continuousOn_const
    (fun _ => 0) (by
      intro n hn
      refine ⟨by simp, ?_⟩
      intro q hq
      simp [hzero])
  rw [Metric.tendstoUniformlyOn_iff] at hbest
  have bad := hbest (1/2) (by norm_num)
  exact (bad.exists.imp fun n hn => hn 0 (by simp [X])).elim (by
    intro n hn
    norm_num at hn)
