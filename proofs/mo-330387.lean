import OMAStatements.S_mo_330387
import Mathlib

theorem OMA.aux330387_left (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := by
  have h : (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      = ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le h0] at hs
    have hs1 : s ∈ Set.Iic (1 : ℝ) := hs.2.trans h1
    simp [Set.indicator_of_mem hs1]
  rw [h]
  simp

theorem OMA.aux330387_integrable (a b : ℝ) :
    IntervalIntegrable ((Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)))
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  exact MeasureTheory.Integrable.indicator
    (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))) measurableSet_Iic

theorem OMA.aux330387_right (t : ℝ) (h1 : 1 ≤ t) :
    (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := by
  have hz : (∫ s in (1 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 0 := by
    rw [intervalIntegral.integral_of_le h1]
    have hc : (∫ s in Set.Ioc (1 : ℝ) t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
        = ∫ _s in Set.Ioc (1 : ℝ) t, (0 : ℝ) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hs1 : s ∉ Set.Iic (1 : ℝ) := by
        simp only [Set.mem_Iic, not_le]
        exact hs.1
      simp [Set.indicator_of_notMem hs1]
    rw [hc]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (OMA.aux330387_integrable 0 1) (OMA.aux330387_integrable 1 t),
    OMA.aux330387_left 1 (by norm_num) le_rfl, hz]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  refine ⟨fun t ht => OMA.aux330387_left t ht.1 ht.2, fun t ht => OMA.aux330387_right t ht, ?_⟩
  intro hd
  have h := hd.hasDerivAt
  have hL : HasDerivWithinAt (fun t : ℝ => t)
      (deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t,
        (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) 1)
      (Set.Icc (1 / 2 : ℝ) 1) 1 := by
    refine (h.hasDerivWithinAt (s := Set.Icc (1 / 2 : ℝ) 1)).congr (fun x hx => ?_) ?_
    · exact (OMA.aux330387_left x (by linarith [hx.1]) hx.2).symm
    · exact (OMA.aux330387_left 1 (by norm_num) le_rfl).symm
  have hR : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ))
      (deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t,
        (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) 1)
      (Set.Icc (1 : ℝ) 2) 1 := by
    refine (h.hasDerivWithinAt (s := Set.Icc (1 : ℝ) 2)).congr (fun x hx => ?_) ?_
    · exact (OMA.aux330387_right x hx.1).symm
    · exact (OMA.aux330387_right 1 le_rfl).symm
  have e1 := (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1
    ⟨by norm_num, le_rfl⟩).eq_deriv _ hL (hasDerivWithinAt_id 1 _)
  have e0 := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1
    ⟨le_rfl, by norm_num⟩).eq_deriv _ hR (hasDerivWithinAt_const 1 _ 1)
  rw [e1] at e0
  norm_num at e0
