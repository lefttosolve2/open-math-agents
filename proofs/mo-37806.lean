import OMAStatements.S_mo_37806

open OMA.S_mo_37806
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37806.main) := by
  intro h
  let b : ContDiffBump ((1 : ℝ), (0 : ℝ)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : ℝ × ℝ → ℝ := b
  have hu : ContDiff ℝ ∞ u := b.contDiff
  have hu1 : ContDiff ℝ 1 u := b.contDiff (n := 1)
  have hleft (y : ℝ) : u (0, y) = 0 := by
    change b (0, y) = 0
    apply b.zero_of_le_dist
    rw [Prod.dist_eq]
    have hdist : b.rOut ≤ dist (0 : ℝ) 1 := by
      change (1 : ℝ) / 2 ≤ dist (0 : ℝ) 1
      norm_num [Real.dist_eq]
    exact hdist.trans (le_max_left _ _)
  have habove (y : ℝ) (hy : 1 ≤ y) : u (1, y) = 0 := by
    change b (1, y) = 0
    apply b.zero_of_le_dist
    have hy0 : 0 ≤ y := by linarith
    rw [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    change (1 : ℝ) / 2 ≤ y
    linarith
  have hcenter : u (1, 0) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hhorizontal (y : ℝ) :
      (∫ x in (0 : ℝ)..1, deriv (fun t : ℝ => u (t, y)) x) = u (1, y) := by
    have hconst : ContDiff ℝ 1 (fun _ : ℝ => y) := contDiff_const
    have hslice : ContDiff ℝ 1 (fun x : ℝ => u (x, y)) :=
      hu1.comp₂ contDiff_id hconst
    have hs := contDiff_one_iff_deriv.mp hslice
    calc
      _ = u (1, y) - u (0, y) :=
        intervalIntegral.integral_deriv_eq_sub
          (fun x _ => hs.1 x) (hs.2.intervalIntegrable _ _)
      _ = _ := by rw [hleft, sub_zero]
  have hgradient (j : ℤ) :
      gx u 0 j = ∫ y in (j : ℝ)..((j : ℝ) + 1), u (1, y) := by
    unfold gx
    simp only [Int.cast_zero, zero_add, hhorizontal]
  have hpos : 0 < gx u 0 0 := by
    rw [hgradient]
    simp only [Int.cast_zero, zero_add]
    apply intervalIntegral.integral_pos zero_lt_one
    · have hconst : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
      exact (hu1.comp₂ hconst contDiff_id).continuous.continuousOn
    · intro y _
      exact b.nonneg
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hcenter]
      exact zero_lt_one
  have hzero : gx u 0 1 = 0 := by
    rw [hgradient]
    simp only [Int.cast_one]
    calc
      _ = ∫ y in (1 : ℝ)..(1 + 1), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 1 + 1)] at hy
        exact habove y hy.1
      _ = 0 := by simp
  obtain ⟨v, _, c, hc⟩ := h u hu b.hasCompactSupport
  have hzero_mem : (0 : ℝ) ∈ Set.Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
    norm_num [Set.mem_Icc]
  have hone_mem : (1 : ℝ) ∈ Set.Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
    norm_num [Set.mem_Icc]
  have hupper_mem : (1 : ℝ) ∈ Set.Icc ((1 : ℤ) : ℝ) (((1 : ℤ) : ℝ) + 1) := by
    norm_num [Set.mem_Icc]
  have hedge0 :=
    (hc 0 0 0 1 hzero_mem hone_mem).symm.trans (hc 0 1 0 1 hzero_mem hupper_mem)
  have hedge1 :=
    (hc 0 0 1 1 hone_mem hone_mem).symm.trans (hc 0 1 1 1 hone_mem hupper_mem)
  linarith only [hedge0, hedge1, hpos, hzero]
