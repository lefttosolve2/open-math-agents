import OMAStatements.S_mo_457020

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hint
  have h1 : IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2)) (Ioc (1 / 2) 1) volume :=
    hint.1
  set c : ℝ := (1 / 2 : ℝ) ^ (2 * k + 2)
  have hc_pos : 0 < c := by positivity
  have hdom : IntegrableOn (fun r : ℝ => c * (1 - r)⁻¹) (Ioc (1 / 2) 1) volume := by
    refine h1.mono' ?_ ?_
    · exact (measurable_const.mul (measurable_const.sub measurable_id).inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hr1 : r = 1
      · subst hr1; simp
      · have hlt : r < 1 := lt_of_le_of_ne hr.2 hr1
        have hpos1 : 0 < 1 - r := by linarith
        have hpos2 : 0 < 1 + r := by linarith [hr.1]
        have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
        have hr_nn : 0 ≤ r := by linarith [hr.1]
        have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
          pow_le_pow_left₀ (by norm_num) hr.1.le _
        have hle_den : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith [hr.2]
        have hnorm : ‖c * (1 - r)⁻¹‖ = c * (1 - r)⁻¹ :=
          Real.norm_of_nonneg (by positivity)
        rw [hnorm]
        have hrew : c * (1 - r)⁻¹ = (1 / 2 : ℝ) ^ (2 * k + 1) / (2 * (1 - r)) := by
          dsimp [c]; rw [pow_succ]; field_simp
        rw [hrew]
        calc (1 / 2 : ℝ) ^ (2 * k + 1) / (2 * (1 - r))
            ≤ r ^ (2 * k + 1) / (2 * (1 - r)) :=
              div_le_div_of_nonneg_right hpow (by positivity)
          _ ≤ r ^ (2 * k + 1) / (1 - r ^ 2) :=
              div_le_div_of_nonneg_left (pow_nonneg hr_nn _) h1mr2 hle_den
  have hinv : IntegrableOn (fun r : ℝ => (1 - r)⁻¹) (Ioc (1 / 2) 1) volume := by
    have hmul : IntegrableOn (fun r : ℝ => c⁻¹ * (c * (1 - r)⁻¹)) (Ioc (1 / 2) 1) volume :=
      hdom.const_mul c⁻¹
    simpa [hc_pos.ne'] using hmul
  have hint_sub : IntervalIntegrable (fun r : ℝ => (1 - r)⁻¹) volume (1 / 2) 1 :=
    ⟨hinv, by rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 1 / 2)]; exact integrableOn_empty⟩
  have hint_x : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (1 - 1 / 2) (1 - 1) := by
    simpa [sub_sub_cancel] using hint_sub.comp_sub_left 1
  rw [sub_self, intervalIntegrable_inv_iff] at hint_x
  rcases hint_x with hzero | hnotmem
  · norm_num at hzero
  · exact hnotmem Set.right_mem_uIcc
