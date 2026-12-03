import OMAStatements.S_mo_371955

namespace OMA.P_mo_371955
open OMA.S_mo_371955 MeasureTheory Set

theorem solution :
    let f : ℝ → ℝ := Set.indicator (Iic 1) (fun _ => 1)
    (∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1) ∧
    (∫ t in (0:ℝ)..1, t*(f t)^2) = 1/2 ∧
    ¬ IntegrableOn (fun t : ℝ => t*((∫ s in (0:ℝ)..t, f s)/t)^2) (Ioi 1) := by
  dsimp only
  have hpart1 : ∀ t ≥ 1, (∫ s in (0:ℝ)..t, Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ)) s) = 1 := by
    intro t ht
    have h1 : (∫ s in (0:ℝ)..1, Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ)) s) = 1 := by
      have hcongr : Set.EqOn (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) (fun _ => (1 : ℝ)) (Set.uIcc 0 1) := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        simp [hs.2]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    have h2 : (∫ s in (1:ℝ)..t, Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ)) s) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      have hae : (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) =ᵐ[volume.restrict (Ioc 1 t)]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hnot : s ∉ Iic (1 : ℝ) := not_le.mpr hs.1
        simp [Set.indicator_of_notMem hnot]
      rw [MeasureTheory.integral_congr_ae hae]
      simp
    have hint1 : IntervalIntegrable (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) volume 0 1 := by
      have hcongr : Set.EqOn (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) (fun _ => (1 : ℝ)) (Set.uIcc 0 1) := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        simp [hs.2]
      exact (intervalIntegrable_const).congr (hcongr.symm.mono Set.uIoc_subset_uIcc)
    have hint2 : IntervalIntegrable (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) volume 1 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hae : (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ))) =ᵐ[volume.restrict (Ioc 1 t)]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hnot : s ∉ Iic (1 : ℝ) := not_le.mpr hs.1
        simp [Set.indicator_of_notMem hnot]
      exact (integrableOn_zero).congr_fun_ae hae.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, add_zero]
  refine ⟨hpart1, ?_, ?_⟩
  · have hcongr : Set.EqOn (fun t : ℝ => t * (Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ)) t) ^ 2)
        (fun t : ℝ => t) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [ht.2]
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    norm_num
  · intro hint
    have heq : Set.EqOn
        (fun t : ℝ => t * ((∫ s in (0:ℝ)..t, Set.indicator (Iic (1 : ℝ)) (fun _ => (1 : ℝ)) s) / t) ^ 2)
        (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := by
      intro t ht
      dsimp only
      have ht1 : (1 : ℝ) < t := ht
      rw [hpart1 t (le_of_lt ht1), Real.rpow_neg_one]
      have ht0 : t ≠ 0 := by linarith
      field_simp [ht0]
    have hnot : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) :=
      hint.congr_fun heq measurableSet_Ioi
    rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)] at hnot
    norm_num at hnot

end OMA.P_mo_371955

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := OMA.P_mo_371955.solution
