import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  have hEq : OMA.S_mo_283791.triangleCuts =
      regionBetween (fun _ => (1/2 : ℝ)) (fun x => x + 1/2) (Ioo 0 (1/2)) ∪
      regionBetween (fun x => x - 1/2) (fun _ => (1/2 : ℝ)) (Ioo (1/2) 1) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_283791.triangleCuts, regionBetween, mem_ofPred_eq, mem_union, mem_Icc,
      mem_Ioo]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
        left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
        · exfalso; linarith
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
        right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · exfalso; linarith
        · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have hdisj : Disjoint
      (regionBetween (fun _ => (1/2 : ℝ)) (fun x => x + 1/2) (Ioo 0 (1/2)))
      (regionBetween (fun x => x - 1/2) (fun _ => (1/2 : ℝ)) (Ioo (1/2) 1)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    simp only at h1 h2 h3 h4
    linarith
  have hm2 : MeasurableSet
      (regionBetween (fun x => x - 1/2) (fun _ => (1/2 : ℝ)) (Ioo (1/2) 1)) :=
    measurableSet_regionBetween (by fun_prop) measurable_const measurableSet_Ioo
  have v1 : volume (regionBetween (fun _ => (1/2 : ℝ)) (fun x => x + 1/2) (Ioo 0 (1/2)))
      = ENNReal.ofReal (1/8) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
      ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo (fun x hx => by simp at hx ⊢; linarith [hx.1])]
    congr 1
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [Pi.sub_apply]
    norm_num [integral_id]
  have v2 : volume (regionBetween (fun x => x - 1/2) (fun _ => (1/2 : ℝ)) (Ioo (1/2) 1))
      = ENNReal.ofReal (1/8) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
      ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo (fun x hx => by simp at hx ⊢; linarith [hx.2])]
    congr 1
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num [integral_id]
  rw [hEq, measure_union hdisj hm2, v1, v2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]
