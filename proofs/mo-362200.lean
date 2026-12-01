import OMAStatements.S_mo_362200
open MeasureTheory
open OMA.S_mo_362200
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  have hn (z : Fin 0 → ℝ) : ‖z‖ = 0 := by
    rw [show z = 0 from Subsingleton.elim _ _ , norm_zero]
  have hd : ∀ x y : Fin 0 → ℝ, weightedDistance (fun _ => 1) 1 x y = 0 := by
    intro x y
    unfold weightedDistance
    have he : {l : ℝ | ∃ c : ℝ → (Fin 0 → ℝ), ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧ l = ∫ t in (0:ℝ)..1, (1:ℝ) ^ (1:ℝ) * ‖deriv c t‖} = {0} := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, hc, hx, hy, hl⟩
        simpa only [hn, mul_zero, intervalIntegral.integral_zero] using hl
      · intro hl
        subst l
        refine ⟨fun _ => 0, contDiff_const, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
        simp only [hn, mul_zero, intervalIntegral.integral_zero]
    rw [he]
    simp
  have hl : lipSeminorm (weightedDistance (fun _ : Fin 0 → ℝ => 1) 1) (fun _ => (-1:ℝ)) = 0 := by
    unfold lipSeminorm
    have he : {s : ℝ | ∃ x y : Fin 0 → ℝ, x ≠ y ∧ s = |(-1:ℝ) - -1| / weightedDistance (fun _ => 1) 1 x y} = ∅ := by
      ext s
      simp
    rw [he]
    exact Real.sSup_empty
  have hf : derivSeminorm (fun _ : Fin 0 → ℝ => 1) 1 (fun _ => (-1:ℝ)) = 0 := by
    simp [derivSeminorm]
  have hh := h (Fin 0 → ℝ) (fun _ => 1) 1 (Measure.dirac 0) (fun _ => -1)
    continuous_const ⟨1, by norm_num, by simp⟩ (by norm_num) (by norm_num)
    (by simpa only [hd] using (integrable_const (0:ℝ)))
    (integrable_const _) (differentiable_const _)
    ⟨0, le_refl _, by simp⟩
  rw [hl, hf] at hh
  norm_num at hh
