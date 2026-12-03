import OMAStatements.S_arxiv_2502_17616

open Set MeasureTheory
open scoped NNReal ENNReal

namespace JordanChartStudy

theorem dense_complement {K : Set ℂ} (hK : OMA.S_arxiv_2502_17616.IsSmoothJordanArc K) :
    Dense Kᶜ := by
  obtain ⟨γ,α,C,hα,_,hC,_,he,hd,_,hh⟩ := hK
  let I := Icc (0:ℝ) 1
  have hz : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  let B : ℝ≥0 := ⟨C + ‖derivWithin γ I 0‖,add_nonneg hC (norm_nonneg _)⟩
  have bound (t : ℝ) (ht : t ∈ I) : ‖derivWithin γ I t‖₊ ≤ B := by
    have h := hh t ht 0 hz
    have ht' : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    rw [sub_zero,abs_of_nonneg ht0] at h
    have hpow := Real.rpow_le_one ht0 ht' hα.le
    change ‖derivWithin γ I t‖ ≤ C + ‖derivWithin γ I 0‖
    have htriangle := norm_sub_norm_le (derivWithin γ I t) (derivWithin γ I 0)
    change ‖derivWithin γ I t - derivWithin γ I 0‖ ≤ C * t ^ α at h
    linarith [mul_le_of_le_one_right hC hpow]
  have hLip := (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_derivWithin_le hd bound
  apply dense_compl_of_dimH_lt_finrank
  rw [←he,Complex.finrank_real_complex]
  calc
    dimH (γ '' I) ≤ dimH I := hLip.dimH_image_le
    _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
    _ < (2:ℕ) := by rw [Real.dimH_univ_eq_finrank]; norm_num

theorem no_uniformization {K : Set ℂ} (hK : OMA.S_arxiv_2502_17616.IsSmoothJordanArc K)
    {a : ℂ} (ha : a ∈ K) {f : ℂ → ℂ} (hf : OMA.S_arxiv_2502_17616.IsUniformization K a f) :
    False := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf.2.2.1
  have hpos : 0 < |M| + 1 := by positivity
  obtain ⟨z,hz,hnear⟩ := Metric.mem_closure_iff.mp (dense_complement hK a)
    ((|M|+1)⁻¹) (inv_pos.mpr hpos)
  have hza : z ≠ a := fun e => hz (e ▸ ha)
  have hn : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hd : ‖z-a‖ < (|M|+1)⁻¹ := by simpa [dist_eq_norm,norm_sub_rev] using hnear
  obtain ⟨w,hw,hef⟩ := hf.1.surjOn (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hz))
  have hupper := hM w (Metric.ball_subset_closedBall hw)
  change f w = (z-a)⁻¹ at hef
  rw [hef,norm_inv] at hupper
  have hl : |M| + 1 < ‖z-a‖⁻¹ := (lt_inv_comm₀ hpos hn).mpr hd
  linarith [le_abs_self M]

end JordanChartStudy

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  exact (JordanChartStudy.no_uniformization hK ha hf).elim
