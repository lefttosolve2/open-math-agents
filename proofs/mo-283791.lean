import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  have hS : OMA.S_mo_283791.triangleCuts =
      regionBetween (fun _ : ℝ => (1 / 2 : ℝ)) (fun x => x + 1 / 2) (Ioo 0 (1 / 2)) ∪
      regionBetween (fun x : ℝ => x - 1 / 2) (fun _ => (1 / 2 : ℝ)) (Ioo (1 / 2) 1) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_283791.triangleCuts, regionBetween, mem_ofPred_eq, mem_union, mem_Icc,
      mem_Ioo]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
        exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
            by linarith, by linarith⟩
        · exfalso; linarith
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
        exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · exfalso; linarith
        · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
            by linarith, by linarith⟩
  have hd : Disjoint
      (regionBetween (fun _ : ℝ => (1 / 2 : ℝ)) (fun x => x + 1 / 2) (Ioo 0 (1 / 2)))
      (regionBetween (fun x : ℝ => x - 1 / 2) (fun _ => (1 / 2 : ℝ)) (Ioo (1 / 2) 1)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    simp only at h2 h3
    linarith
  have hm2 : MeasurableSet
      (regionBetween (fun x : ℝ => x - 1 / 2) (fun _ => (1 / 2 : ℝ)) (Ioo (1 / 2) 1)) :=
    measurableSet_regionBetween (measurable_id.sub_const _) measurable_const measurableSet_Ioo
  have hi1 : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Ioo 0 (1 / 2)) volume :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun x : ℝ => x + 1 / 2) (Ioo 0 (1 / 2)) volume :=
    ((continuous_id.add continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi3 : IntegrableOn (fun x : ℝ => x - 1 / 2) (Ioo (1 / 2) 1) volume :=
    ((continuous_id.sub continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi4 : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Ioo (1 / 2) 1) volume :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have e1 : ∫ y in Ioo (0 : ℝ) (1 / 2),
      (((fun x : ℝ => x + 1 / 2) - (fun _ : ℝ => (1 / 2 : ℝ))) : ℝ → ℝ) y = (1 / 8 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [integral_id]
    norm_num
  have e2 : ∫ y in Ioo (1 / 2 : ℝ) 1,
      (((fun _ : ℝ => (1 / 2 : ℝ)) - (fun x : ℝ => x - 1 / 2)) : ℝ → ℝ) y = (1 / 8 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have : ∀ y : ℝ, (((fun _ : ℝ => (1 / 2 : ℝ)) - (fun x : ℝ => x - 1 / 2)) : ℝ → ℝ) y
        = 1 - y := by
      intro y; simp only [Pi.sub_apply]; ring
    simp only [this]
    rw [intervalIntegral.integral_comp_sub_left (fun x => x) 1, integral_id]
    norm_num
  rw [hS, measure_union hd hm2, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hi1 hi2 measurableSet_Ioo (fun x hx => by linarith [hx.1]),
    volume_regionBetween_eq_integral hi3 hi4 measurableSet_Ioo (fun x hx => by linarith [hx.2]),
    e1, e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 8 + 1 / 8 : ℝ) = 1 / 4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
