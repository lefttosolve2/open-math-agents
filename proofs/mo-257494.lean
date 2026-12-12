import OMAStatements.S_mo_257494

open OMA.S_mo_257494

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hneg : ∀ x : ℝ, x < 0 → F x = 0 := by
    intro x hx
    simp [F, add_sub_cancel_left, not_le.mpr hx]
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2 := by
    intro x hx0 hx34
    have ha0 : 0 ≤ (1 / 4 : ℝ) + x := by linarith
    have ha1 : (1 / 4 : ℝ) + x ≤ 1 := by linarith
    let g : ℝ → ℝ := fun v => max (v - ((1 / 4 : ℝ) + x)) 0
    have hg : Continuous g := by
      dsimp [g]
      fun_prop
    have hF : F x = ∫ v in (0 : ℝ)..1, g v := by
      unfold F
      apply intervalIntegral.integral_congr
      intro v _
      simp only [add_sub_cancel_left, if_pos hx0, g, sub_add_eq_sub_sub]
    have hleft : (∫ v in (0 : ℝ)..((1 / 4 : ℝ) + x), g v) = 0 := by
      calc
        (∫ v in (0 : ℝ)..((1 / 4 : ℝ) + x), g v) =
            ∫ v in (0 : ℝ)..((1 / 4 : ℝ) + x), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [Set.uIcc_of_le ha0] at hv
          dsimp [g]
          exact max_eq_right (sub_nonpos.mpr hv.2)
        _ = 0 := by simp
    have hright :
        (∫ v in ((1 / 4 : ℝ) + x)..1, g v) =
          ∫ v in ((1 / 4 : ℝ) + x)..1, (v - ((1 / 4 : ℝ) + x)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ha1] at hv
      dsimp [g]
      exact max_eq_left (sub_nonneg.mpr hv.1)
    have hgi0 : IntervalIntegrable g MeasureTheory.volume 0 ((1 / 4 : ℝ) + x) :=
      hg.intervalIntegrable _ _
    have hgi1 : IntervalIntegrable g MeasureTheory.volume ((1 / 4 : ℝ) + x) 1 :=
      hg.intervalIntegrable _ _
    have hid :
        IntervalIntegrable (fun v : ℝ => v) MeasureTheory.volume ((1 / 4 : ℝ) + x) 1 :=
      continuous_id.intervalIntegrable _ _
    have hconst :
        IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ) + x) MeasureTheory.volume
          ((1 / 4 : ℝ) + x) 1 :=
      continuous_const.intervalIntegrable _ _
    calc
      F x = ∫ v in (0 : ℝ)..1, g v := hF
      _ = (∫ v in (0 : ℝ)..((1 / 4 : ℝ) + x), g v) +
          ∫ v in ((1 / 4 : ℝ) + x)..1, g v :=
        (intervalIntegral.integral_add_adjacent_intervals hgi0 hgi1).symm
      _ = ∫ v in ((1 / 4 : ℝ) + x)..1, (v - ((1 / 4 : ℝ) + x)) := by
        rw [hleft, hright, zero_add]
      _ = (3 / 4 - x) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub hid hconst, integral_id]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
  refine ⟨hneg, hpos, ?_⟩
  intro hc
  have hF0 : F 0 = 9 / 32 := by
    rw [hpos 0 le_rfl (by norm_num)]
    norm_num
  obtain ⟨δ, hδ, hbound⟩ :=
    (Metric.continuousAt_iff.mp hc) (9 / 32) (by norm_num)
  let y : ℝ := -δ / 2
  have hdist : dist y 0 = δ / 2 := by
    rw [Real.dist_eq, sub_zero]
    dsimp [y]
    rw [abs_div, abs_neg, abs_of_pos hδ]
    norm_num
  have hy : dist y 0 < δ := by
    rw [hdist]
    linarith
  have hyneg : y < 0 := by
    dsimp [y]
    linarith
  have hb := hbound hy
  rw [hneg y hyneg, hF0] at hb
  norm_num [Real.dist_eq] at hb
