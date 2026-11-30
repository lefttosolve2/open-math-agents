import OMAStatements.S_mo_257494

open OMA.S_mo_257494 Set Filter Topology MeasureTheory

private theorem negative (x : ℝ) (hx : x < 0) : F x = 0 := by
  unfold F
  simp [add_sub_cancel_left,show ¬ (0 ≤ x) by linarith]

private theorem positiveSide (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    F x = (3/4-x)^2/2 := by
  let t := 1/4+x
  let g := fun v : ℝ => max (v-t) 0
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have hg : Continuous g := (continuous_id.sub continuous_const).max continuous_const
  have h0 : (∫ v in (0:ℝ)..t, g v) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le ht] at hv
        exact max_eq_right (sub_nonpos.mpr hv.2)
      _ = 0 := intervalIntegral.integral_zero
  have h1 : (∫ v in t..(1:ℝ), g v) = ∫ v in t..(1:ℝ), v-t := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht'] at hv
    exact max_eq_left (sub_nonneg.mpr hv.1)
  calc
    F x = ∫ v in (0:ℝ)..1, g v := by
      unfold F
      apply intervalIntegral.integral_congr
      intro v _
      change (if 0 ≤ v+x-v then max (v-1/4-x) 0 else 0) = max (v-t) 0
      rw [show v+x-v=x by ring,if_pos hx]
      congr 1
      dsimp [t]
      ring
    _ = (∫ v in (0:ℝ)..t, g v)+(∫ v in t..(1:ℝ), g v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 t) (hg.intervalIntegrable t 1)).symm
    _ = _ := by
      have hi : IntervalIntegrable (fun v : ℝ => v) volume t 1 :=
        continuous_id.intervalIntegrable _ _
      have hj : IntervalIntegrable (fun _ : ℝ => t) volume t 1 :=
        continuous_const.intervalIntegrable _ _
      rw [h0,zero_add,h1,intervalIntegral.integral_sub hi hj,integral_id,
        intervalIntegral.integral_const]
      simp [smul_eq_mul,t]
      <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  refine ⟨negative,positiveSide,?_⟩
  intro h
  have hseq : Tendsto (fun n : ℕ => -(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hzero : (F ∘ fun n : ℕ => -(1/((n:ℝ)+1))) = fun _ => 0 := by
    funext n
    exact negative _ (neg_lt_zero.mpr (by positivity))
  have hc := h.tendsto.comp hseq
  rw [hzero] at hc
  have hf : F 0 = 0 := tendsto_nhds_unique hc tendsto_const_nhds
  rw [positiveSide 0 (by norm_num) (by norm_num)] at hf
  norm_num at hf