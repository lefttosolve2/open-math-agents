import OMAStatements.S_mo_386490
import Mathlib


open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hinv1 : 1 / p ≤ (1 : ℝ) := by
    rw [div_le_one hp0]; exact hp.le
  refine ⟨Measure.dirac (1 / 2 : ℝ), Measure.dirac (0 : ℝ), fun x => min |x| 1,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : |min |x| 1 - min |y| 1| ≤ |x - y| := by
      have h := abs_min_sub_min_le_max |x| 1 |y| 1
      have h' := abs_abs_sub_abs_le_abs_sub x y
      simp only [sub_self, abs_zero] at h
      exact h.trans (max_le h' (abs_nonneg _))
    have h2 : |min |x| 1 - min |y| 1| ≤ 1 := by
      have hx0 : (0 : ℝ) ≤ min |x| 1 := le_min (abs_nonneg _) zero_le_one
      have hy0 : (0 : ℝ) ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
      have hx1 : min |x| 1 ≤ (1 : ℝ) := min_le_right _ _
      have hy1 : min |y| 1 ≤ (1 : ℝ) := min_le_right _ _
      rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq]
    rcases le_total |x - y| 1 with hd | hd
    · have h3 : |x - y| ^ (1 : ℝ) ≤ |x - y| ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hd hinv0 hinv1
      rw [Real.rpow_one] at h3
      exact h1.trans h3
    · exact h2.trans (Real.one_le_rpow hd hinv0)
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · have hγ : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.fst = Measure.dirac (1 / 2 : ℝ) ∧
        (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.snd = Measure.dirac (0 : ℝ) :=
      ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
    have hle : OMA.S_mo_386490.WpPow p (Measure.dirac (1 / 2 : ℝ)) (Measure.dirac (0 : ℝ)) ≤
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) :=
      iInf₂_le (f := fun (γ : Measure (ℝ × ℝ))
        (_ : γ.map Prod.fst = Measure.dirac (1 / 2 : ℝ) ∧ γ.map Prod.snd = Measure.dirac (0 : ℝ)) =>
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂γ) _ hγ
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_dirac, integral_dirac, integral_dirac]
    have hlt : ((1 : ℝ) / 2) ^ p < ((1 : ℝ) / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
    rw [Real.rpow_one] at hlt
    have hd : dist ((1 : ℝ) / 2) 0 = 1 / 2 := by
      rw [Real.dist_eq]; norm_num
    have hf : min |(1 : ℝ) / 2| 1 - min |(0 : ℝ)| 1 = 1 / 2 := by
      norm_num [abs_of_pos]
    simp only [hd, hf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt
