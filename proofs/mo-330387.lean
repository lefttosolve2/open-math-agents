import OMAStatements.S_mo_330387

namespace OMA.P_mo_330387
open OMA.S_mo_330387 MeasureTheory Set

private lemma eval_int (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = min t 1 := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Iic,
    setIntegral_const, smul_eq_mul, mul_one, Ioc_inter_Iic,
    Real.volume_real_Ioc_of_le (le_min ht zero_le_one), sub_zero]

theorem solution :
    (∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t) ∧
    (∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1) ∧
    ¬ DifferentiableAt ℝ
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) 1 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := fun t ht => by
    rw [eval_int t ht.1, min_eq_left ht.2]
  have h2 : ∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := fun t ht => by
    rw [eval_int t (le_trans zero_le_one ht), min_eq_right ht]
  refine ⟨h1, h2, fun hdiff => ?_⟩
  set L : ℝ := deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) 1
  have hL : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) L 1 := hdiff.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hL
  have hleft : Filter.Tendsto (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
        (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1))
      (nhdsWithin (0 : ℝ) (Iio (0 : ℝ))) (nhds L) := by
    have hsub : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_lt hx
    have h1eq := h1 1 ⟨zero_le_one, le_rfl⟩
    have hfun : (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
          (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1)) =
        (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
          (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) -
          (∫ s in (0 : ℝ)..1, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s))) := by
      funext h; rw [h1eq]
    rw [hfun]
    exact hslope.mono_left (nhdsWithin_mono 0 hsub)
  have hleft1 : Filter.Tendsto (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
        (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1))
      (nhdsWithin (0 : ℝ) (Iio (0 : ℝ))) (nhds (1 : ℝ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
      with h hh1 hh2
    have hmem : 1 + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [Set.mem_Ioi.mp hh2], by linarith [Set.mem_Iio.mp hh1]⟩
    rw [h1 (1 + h) hmem, smul_eq_mul, add_sub_cancel_left, inv_mul_cancel₀ (ne_of_lt hh1)]
  have hright : Filter.Tendsto (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
        (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1))
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds L) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
    have h1eq := h1 1 ⟨zero_le_one, le_rfl⟩
    have hfun : (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
          (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1)) =
        (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
          (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) -
          (∫ s in (0 : ℝ)..1, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s))) := by
      funext h; rw [h1eq]
    rw [hfun]
    exact hslope.mono_left (nhdsWithin_mono 0 hsub)
  have hright0 : Filter.Tendsto (fun h : ℝ => h⁻¹ • ((∫ s in (0 : ℝ)..(1 + h),
        (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) - 1))
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hge : 1 + h ≥ (1 : ℝ) := by linarith [Set.mem_Ioi.mp hh]
    rw [h2 (1 + h) hge, sub_self, smul_zero]
  have hL1 : L = 1 := tendsto_nhds_unique hleft hleft1
  have hL0 : L = 0 := tendsto_nhds_unique hright hright0
  linarith

end OMA.P_mo_330387

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := OMA.P_mo_330387.solution
