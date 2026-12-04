import OMAStatements.S_mo_371955

open MeasureTheory Set
namespace D7Hardy

noncomputable def cut (s : ℝ) : ℝ := (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) s
noncomputable def F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, cut s

lemma hint (a b : ℝ) : IntervalIntegrable cut volume a b := by
  rw [intervalIntegrable_iff]
  exact ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).def').indicator
    measurableSet_Iic

lemma below (t : ℝ) (ht : t ≤ 1) : F t = t := by
  unfold F
  calc
    _ = ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      change min 0 t ≤ s ∧ s ≤ max 0 t at hs
      have hs1 : s ≤ 1 := hs.2.trans (max_le (by norm_num) ht)
      simp only [cut, indicator_of_mem (show s ∈ Iic (1 : ℝ) from hs1)]
    _ = t := by simp

lemma above (t : ℝ) (ht : 1 ≤ t) : F t = 1 := by
  have hz : (∫ s in (1 : ℝ)..t, cut s) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ = ∫ s in Ioc (1 : ℝ) t, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        simp only [cut, indicator_of_notMem (show s ∉ Iic (1 : ℝ) by
          exact not_le.mpr hs.1)]
      _ = 0 := by simp
  have he := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t)
  change F 1 + (∫ s in (1 : ℝ)..t, cut s) = F t at he
  rw [below 1 le_rfl, hz, add_zero] at he
  exact he.symm


lemma whole : type_of% @OMA.S_mo_371955.main := by
  change (∀ t ≥ 1, F t = 1) ∧
    (∫ t in (0:ℝ)..1, t*(cut t)^2) = 1/2 ∧
    ¬ IntegrableOn (fun t : ℝ => t*(F t/t)^2) (Ioi 1)
  refine ⟨above, ?_, ?_⟩
  · calc
      _ = ∫ t in (0:ℝ)..1, t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht1 : t ≤ 1 := by
          have hh := ht.2
          norm_num at hh
          exact hh
        simp only [cut, indicator_of_mem (show t ∈ Iic (1:ℝ) from ht1), one_pow, mul_one]
      _ = 1/2 := by norm_num
  · intro h
    have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi (1:ℝ)) :=
      h.congr_fun (fun t ht => by
        change t*(F t/t)^2 = t⁻¹
        rw [above t ht.le]
        field_simp [show t ≠ 0 from (lt_trans (by norm_num : (0:ℝ)<1) ht).ne']) measurableSet_Ioi
    exact not_integrableOn_Ioi_inv hi

end D7Hardy

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := D7Hardy.whole
